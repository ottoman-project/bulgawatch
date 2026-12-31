#!/usr/bin/env python3
import unittest
from unittest.mock import patch

from benchmark_playback import passes_gate, summary


class Reports(unittest.TestCase):
    def setUp(self):
        self.stats = dict(elapsed_s='5.1', position_s='5', video_ended='false', presented='301', present_calls='301', redraws='2', seeks='0', rate_changes='0',
                          paused='false', seek_failed='0', video_generation='0', gpu_samples='303', upload_samples='301',
                          encode_samples='303', submit_samples='303', wait_samples='0', gpu_in_flight='0', gpu_in_flight_peak='2', gpu_completed='303', gpu_shown='303',
                          gpu_frame_limit='2', display_enabled='1', display_presented='303', display_requests='303', display_video='301',
                          display_invalid='0', display_untracked='0',
                          state='playing', completion_av_samples='301', late_dropped='0')
        self.log = ('[benchmark] section=start startup_ms=200 output_width=1920 output_height=1080 scale=2 controls=0 seconds=5\n'
                    '[benchmark] section=final deadline=1 elapsed_s=5.01 presents=301 redraws=2 controls_completed=0 '
                    'controls_expected=0 poll_gap_max_ms=10 rss_valid=1 rss_peak_bytes=123456 intermediate_peak_bytes=123 shown_frames=301 shown_redraws=2\n')

    def parse(self, log=None, controls=False, code=0, gpu_frames=2, video_only=False):
        with patch('benchmark_playback.reports', return_value=(self.stats, [])):
            return summary('', self.log if log is None else log, code, controls, 5, 1920, 1080, gpu_frames, video_only)

    def test_vp8_video_only(self):
        with self.assertRaises(ValueError):
            self.parse(video_only=True)
        self.stats.update(state='absent', completion_av_samples='0', rebuffer_events='0')
        record = self.parse(video_only=True)
        self.assertTrue(passes_gate(record))
        for key in ('late_dropped', 'rebuffer_events'):
            with patch.dict(self.stats, {key: '1'}):
                self.assertFalse(passes_gate(record))
        with patch.dict(record, displayed_fps=59.49):
            self.assertFalse(passes_gate(record))

    def test_complete(self):
        record = self.parse()
        self.assertEqual(record['status'], 'completed')
        self.assertAlmostEqual(record['observed_fps'], 300 / 5.01)
        self.assertAlmostEqual(record['displayed_fps'], 300 / 5.01)
        self.stats['late_dropped'] = '3'
        self.assertAlmostEqual(self.parse()['late_drop_percent'], 300 / 304)

    def test_one_frame_limit(self):
        self.stats.update(gpu_frame_limit='1', gpu_in_flight_peak='1')
        self.assertEqual(self.parse(gpu_frames=1)['status'], 'completed')
        self.stats['gpu_in_flight_peak'] = '2'
        with self.assertRaises(ValueError):
            self.parse(gpu_frames=1)

    def test_deferred_calls_do_not_count_as_submissions(self):
        self.stats['present_calls'] = '306'
        self.assertEqual(self.parse()['status'], 'completed')
        for key in ('encode_samples', 'submit_samples', 'wait_samples', 'gpu_samples'):
            with patch.dict(self.stats, {key: '308'}), self.assertRaises(ValueError):
                self.parse()

    def test_async_accounting(self):
        for changes in ({'gpu_in_flight': '3'}, {'gpu_in_flight_peak': '3'}, {'gpu_completed': '302'}, {'wait_samples': '1'}):
            with patch.dict(self.stats, changes), self.assertRaises(ValueError):
                self.parse()
        self.stats.update(gpu_samples='302', gpu_completed='302', gpu_shown='302', gpu_in_flight='1', display_requests='302', display_presented='302', display_video='300')
        record = self.parse(self.log.replace('shown_frames=301', 'shown_frames=300'))
        self.assertAlmostEqual(record['observed_fps'], 299 / 5.01)

    def test_native_failures(self):
        bad = ['', self.log + '[benchmark] section=missed action=seek-forward\n',
               self.log + '[benchmark] section=error reason=window-occluded\n',
               self.log + '[benchmark] section=error reason=system-sleep sleep_s=60\n',
               self.log.replace('deadline=1', 'deadline=0'), self.log.replace('elapsed_s=5.01', 'elapsed_s=1'),
               self.log.replace('output_width=1920', 'output_width=960'),
               self.log.replace('presents=301', 'presents=300'), self.log.replace('rss_valid=1', 'rss_valid=0'),
               self.log.replace('poll_gap_max_ms=10', 'poll_gap_max_ms=nan'), self.log + self.log]
        for log in bad:
            with self.subTest(log=log), self.assertRaises(ValueError):
                self.parse(log)
        with self.assertRaises(ValueError):
            self.parse(code=1)

    def test_player_failures(self):
        for key, value in [('elapsed_s', '65'), ('elapsed_s', '1'), ('position_s', '0'),
                           ('video_ended', 'true'), ('presented', '0'), ('seeks', '1'), ('rate_changes', '1'), ('video_generation', '1'),
                           ('paused', 'true'), ('seek_failed', '1'), ('gpu_samples', '0'), ('upload_samples', '0'),
                           ('gpu_frame_limit', '1'), ('display_enabled', '0'), ('display_presented', '0'), ('display_requests', '302'),
                           ('display_invalid', '1'), ('display_untracked', '1'), ('state', 'absent'), ('completion_av_samples', '0')]:
            with self.subTest(key=key), patch.dict(self.stats, {key: value}), self.assertRaises(ValueError):
                self.parse()

    def test_controls(self):
        self.stats.update(seeks='2', rate_changes='2', video_generation='2')
        actions = ['resize-small', 'resize-restore', 'seek-forward', 'seek-back', 'speed-up', 'speed-reset']
        log = self.log.replace('controls_completed=0', 'controls_completed=6')
        for index, action in enumerate(actions):
            w, h = (960, 540) if index == 0 else (1920, 1080)
            log += f'[benchmark] section=control action={action} latency_ms=10 output_width={w} output_height={h}\n'
        self.assertEqual(len(self.parse(log, controls=True)['controls']), 6)
        with self.assertRaises(ValueError):
            self.parse(log.replace('action=speed-up', 'action=unexpected'), controls=True)
        with self.assertRaises(ValueError):
            self.parse(log, controls=False)


if __name__ == '__main__':
    unittest.main()

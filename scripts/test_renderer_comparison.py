#!/usr/bin/env python3
import math
from pathlib import Path
import tempfile
import unittest

import numpy as np

from benchmark_renderers import (Case, bt2390, fixture, pq, quality, readback, scale_chart,
                                  srgb, summarize)


class RendererComparisonTest(unittest.TestCase):
    def test_rgb_metrics(self):
        black = np.zeros((16, 8, 1))
        gray = np.full((16, 8, 3), .5)
        identical = quality(black, gray * 0)
        self.assertIsNone(identical["psnr_db"])
        self.assertEqual(identical["ssim"], 1)
        measured = quality(black, gray)
        self.assertAlmostEqual(measured["psnr_db"], 20 * math.log10(2))
        self.assertAlmostEqual(measured["ssim"], .0001 / (.25 + .0001))
        gray[:8] = 0
        self.assertAlmostEqual(quality(black, gray)["ssim"], (1 + measured["ssim"]) / 2)
        with self.assertRaises(ValueError):
            quality(black, gray[:8])

    def test_transfer_functions(self):
        self.assertAlmostEqual(pq(100), .50807842, places=7)
        self.assertAlmostEqual(pq(1000), .75182710, places=7)
        self.assertAlmostEqual(bt2390(pq(0)), 0)
        self.assertAlmostEqual(bt2390(pq(10)), 10)
        self.assertAlmostEqual(bt2390(pq(1000)), 100)
        self.assertTrue(np.all(np.diff(bt2390(np.linspace(0, pq(1000), 1024))) >= 0))
        self.assertAlmostEqual(srgb(.18), .46135613, places=7)

    def test_alias_reference(self):
        self.assertGreater(scale_chart("down", 3840)[-1].std(), .05)
        np.testing.assert_allclose(scale_chart("down", 1920)[-1], srgb(.4), atol=1e-6)

    def test_controls_share_input_and_reference(self):
        for scene, feature in (("gradient", "deband"), ("chroma", "bicubic")):
            a, x = fixture(Case(scene, "base", 128, 128))
            b, y = fixture(Case(scene, feature, 128, 128))
            self.assertEqual(len(a), 128 * 72 * 3 // 2)
            self.assertEqual(a, b)
            np.testing.assert_array_equal(x, y)

    def test_hdr_readback(self):
        case = Case("hdr", "bt2390", 128, 128)
        source, ref = fixture(case)
        self.assertEqual(len(source), 128 * 72 * 3)
        codes = np.frombuffer(source, "<u2", count=128)
        signal = bt2390((codes.astype(float) - 64) / 876)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.raw"
            for renderer, unit in (("bulga", 100), ("libplacebo", 203)):
                frame = np.broadcast_to((signal / unit)[None, :, None], (72, 128, 4)).astype("<f2")
                frame.tofile(path)
                scores, _, _ = readback(case, renderer, path, ref)
                self.assertLess(scores["max_error_nits"], .05)
                self.assertGreater(scores["ssim"], .9999)
            frame[0, 0, 1] = np.nan
            frame.tofile(path)
            with self.assertRaises(ValueError):
                readback(case, "bulga", path, ref)
            path.write_bytes(b"short")
            with self.assertRaises(ValueError):
                readback(case, "bulga", path, ref)

    def test_summary(self):
        runs = [{"rss_bytes": m * 2**20, "metal_bytes": 3 * 2**20,
                 "wall_ms": [m, m+1], "gpu_ms": [m/2, (m+1)/2]} for m in (1, 3)]
        result = summarize(runs)
        self.assertEqual(result["peak_rss_mib"], 3)
        self.assertEqual(result["metal_mib"], 3)
        self.assertEqual(result["wall_ms"], 2.5)
        self.assertAlmostEqual(result["wall_ms_p95"], 3.85)
        self.assertEqual(result["gpu_ms"], 1.25)


if __name__ == "__main__":
    unittest.main()

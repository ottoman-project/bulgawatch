#!/usr/bin/env python3
"""Check that resetting and decoding a second time needs no additional heap allocations."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--decoder', type=Path, required=True, help='probe built with --instrument=runtime')
    parser.add_argument('--vectors', type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        trace = Path(root)/'trace.jsonl'
        for file in sorted(args.vectors.glob('testvector*.bit')):
            for channels in (1, 2):
                counts = []
                for flag in ('--verify', '--verify-twice'):
                    trace.unlink(missing_ok=True)
                    subprocess.run([args.decoder, flag, str(channels), file], check=True,
                                   env=dict(os.environ, YUGO_TRACE=str(trace)))
                    events = [json.loads(line) for line in trace.read_text().splitlines()]
                    counts.append(next(row['value'] for row in events if row.get('name') == 'allocations'))
                assert counts[0] == counts[1], (file.name, channels, counts)
                print(file.stem, channels, 'channels, extra allocations on second pass:', counts[1]-counts[0])
        if len(list(args.vectors.glob('testvector*.bit'))) != 12:
            raise ValueError('expected all twelve test vectors')


if __name__ == '__main__':
    main()

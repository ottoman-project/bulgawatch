#!/usr/bin/env python3
import json
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
Path(sys.argv[2]).write_text("static const char bulga_video_source[] = " + json.dumps(source) + ";\n")

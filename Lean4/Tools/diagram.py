#!/usr/bin/env python3
"""Compare the offline journal viewer with Lean's export and the actual route files."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

base=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("build",type=Path, help="directory produced by build.py --keep")
ap.add_argument("--lean", default="lean")
ap.add_argument("--write",type=Path, help="write a NEW copy of the viewer instead of checking")
args=ap.parse_args()
build=args.build.resolve()
exe=shutil.which(args.lean)
if not exe:
    raise SystemExit("Lean 4.19.0 required")
lines=subprocess.check_output([str(Path(exe).absolute()),"--run",base/"Report.lean"],
          cwd=build,env={**os.environ,"LEAN_PATH":str(build)},encoding="utf8").splitlines()
rows=[list(map(int,line.split(','))) for line in lines]
tiles=rows.pop(0)
assert len(tiles)==169 and len(rows)==28*22
routes=[]
for j in range(1,29):
    group=[r for r in rows if r[0]==j]
    assert len(group)==22 and group[13][3]==106 and group[13][15]==506
    assert group[-1][8]==13 and group[-1][15]==1058
    route=(base/"Routes"/f"{j:02d}.h5route").read_text(encoding='utf-8')
    routes.append([group[0][1],[r[2:-1]+[hex(r[-1])] for r in group],route])
data=json.dumps([tiles,routes],separators=(',',':')).replace('<',r'\u003c')
page=(base/"28-orders.html").read_text(encoding="utf-8")
before,body=page.split('<script type="application/json" id="orders-data">')
previous,after=body.split('</script>',1)
if args.write:
    with args.write.open("x",encoding="utf8",newline="\n") as file:
        file.write(before+'<script type="application/json" id="orders-data">'+data+'</script>'+after)
else:
    if previous!=data:
        raise ValueError("displayed data do not agree with Lean's output")
    print("PASS 169 cells, 28 recordings, 616 journal entries from Report.lean")

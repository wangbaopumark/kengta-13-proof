#!/usr/bin/env python3
"""Build every proof from source in an empty directory, using only the Python standard library."""
from __future__ import annotations
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

ROOT = Path(__file__).resolve().parent
TOTAL = 332133
ORDERS = 6710
COMMON = ("Floor Combat Game Terrain Envelope Steps Kings Simulation Witness "
          "Requests Checker Decode Maximum Journal Pattern Examples").split()
KERNEL = ("Static Circuit WireProof GateProof AllInputs Packing ReadRows KernelData Shape Prizes "
          "Checkpoint Refund Geometry Shortcuts Split Middle Progress RoyalLog Options Advance Boundary Guide "
          "CheckOrder Catalog OrderData ExitRule Recordings Tests Realize").split()
START = time.monotonic()

def say(*values):
    print(f"[{time.monotonic() - START:7.1f}s]", *values, flush=True)

def read64(s, p, count):
    result = 0
    for x in reversed(s[p:p+count]):
        if x < 48 or x > 111:
            raise ValueError(f"bad data at {p}")
        result = result * 64 + x - 48
    return result

class Hints:
    """Only the proposed references travel through Python. Each is checked by Lean."""
    def __init__(self, folder, family):
        rows,links,width = ("order.dat","order-links.dat",76) if family.order else ("rows.dat","links.dat",38)
        data = (folder / "Data" / rows).read_bytes()
        self.links = (folder / "Data" / links).read_bytes()
        self.limit = TOTAL + (ORDERS if family.order else 0)
        if len(data) != family.total * width:
            raise ValueError(f"unexpected size for {rows}")
        self.off = [read64(data, i*width+33, 5) for i in range(family.total)]
        self.off.append(len(self.links))
        if self.off[0] != 0 or self.off != sorted(self.off) or any(p%4 for p in self.off):
            raise ValueError("bad hint offsets")

    def for_row(self, i):
        code = 0
        for p in range(self.off[i+1]-4, self.off[i]-1, -4):
            ref = read64(self.links, p, 4)
            if ref >= self.limit:
                raise ValueError(f"bad reference from row {i}")
            code = (code << 20) + ref
        return hex(code)

def balanced(proofs, join):
    if len(proofs) == 1:
        return proofs[0]
    mid = len(proofs)//2
    return "(" + join + " " + balanced(proofs[:mid],join) + " " + balanced(proofs[mid:],join) + ")"

class Family:
    """Parameters for the two independent proof tables."""
    def __init__(self, order):
        self.order = order
        if order:
            self.total, self.size = ORDERS, 512
            self.prefix, self.result = "Group", "OrderComplete"
            self.imported, self.ns = "OrderData", "Keng.Order"
            self.merge, self.check = "combine", "batch"
            self.prop = f"Checked (Packed.pool Packed.data) {TOTAL} cards {ORDERS}"
            self.thm = "order_data"
        else:
            self.total, self.size = TOTAL, 2048
            self.prefix, self.result = "Part", "Complete"
            self.imported, self.ns = "KernelData", "Keng.Packed"
            self.merge, self.check = "join", "verified"
            self.prop = f"Span data {TOTAL}"
            self.thm = "complete"
        self.parts = list(range(0, self.total, self.size))

    def name(self, i):
        return f"{self.prefix}{i:06d}"

    def preamble(self):
        return f"set_option maxHeartbeats 0\nset_option maxRecDepth 65536\nnamespace {self.ns}\n"

    def block(self, folder, hints, start, step):
        name = self.name(start)
        end = min(self.total,start+self.size)
        proofs = []
        with (folder / (name+".lean")).open("w", encoding="utf-8", newline="\n") as f:
            f.write(f"import {self.imported}\n"+self.preamble())
            for i in range(start,end,step):
                j = min(end,i+step)
                th = f"slice{i}"
                f.write(f"theorem {th} : {self.prop} {i} {j} :=\n  {self.check} [\n    ")
                f.write(",\n    ".join(hints.for_row(x) for x in range(i,j)))
                f.write("] (by decide +kernel)\n")
                proofs.append(th)
            f.write(f"theorem part{start} : {self.prop} {start} {end} :=\n  {balanced(proofs,self.merge)}\n")
            f.write(f"end {self.ns}\n")
        return name

    def assemble(self, folder):
        with (folder/(self.result+".lean")).open("w",encoding="utf-8",newline="\n") as f:
            for i in self.parts:
                f.write(f"import {self.name(i)}\n")
            f.write(self.preamble())
            f.write(f"theorem {self.thm} : {self.prop} 0 {self.total} :=\n  ")
            f.write(balanced([f"part{i}" for i in self.parts],self.merge))
            f.write(f"\nend {self.ns}\n")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    p.add_argument("--jobs", type=int, default=4, help="concurrent Lean processes")
    p.add_argument("--slice", type=int, default=128, help="rows per kernel reduction")
    p.add_argument("--keep", type=Path, help="new, non-existing output directory")
    p.add_argument("--records", type=Path, help="optional new output file for trace comparison")
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--fast", action="store_true", help="only run the compiler-assisted variant")
    modes.add_argument("--all", action="store_true", help="also run the compiler-assisted variant")
    a = p.parse_args()
    if min(a.jobs,a.slice) < 1:
        p.error("jobs and slice must be positive")
    if a.records and a.records.exists():
        p.error("records path must be new")
    exe = shutil.which(a.lean)
    if not exe:
        p.error("Lean 4.19.0 not found. Specify --lean PATH")
    exe = str(Path(exe).absolute())
    env = os.environ.copy()
    env.pop("LEAN_PATH",None)
    for k in ("LEAN_SRC_PATH","LEAN_SYSROOT"):
        env.pop(k,None)
    env["LEAN_NUM_THREADS"] = "1"
    tmp = None
    if a.keep:
        dst = a.keep.resolve()
        dst.mkdir(parents=True, exist_ok=False)
    else:
        tmp = tempfile.TemporaryDirectory(prefix="kengta-lean-")
        dst = Path(tmp.name)
    for source in ROOT.glob("*.lean"):
        shutil.copy2(source,dst/source.name)
    shutil.copy2(ROOT/"lean-toolchain",dst/"lean-toolchain")
    shutil.copytree(ROOT/"Data",dst/"Data")
    env["LEAN_PATH"] = str(dst)
    def run(cmd):
        r = subprocess.run([exe]+cmd,cwd=dst,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           encoding="utf-8", errors="replace")
        if r.returncode:
            raise RuntimeError("lean " + " ".join(cmd) + "\n" + r.stdout[:6000])
        return r.stdout
    def compile_module(name):
        output = run(["-j1","-s","65536","-DwarningAsError=true","-o",name+".olean","./"+name+".lean"])
        if "sorryAx" in output:
            raise RuntimeError(output[:3000])
        return output.strip()
    def unit(name):
        output = compile_module(name)
        say(name, "OK")
        if output:
            print(output,flush=True)
        return output

    version = run(["--version"]).strip()
    say(version)
    if not re.search(r"version 4\.19\.0\b",version):
        p.error("This package pins Lean 4.19.0.")
    say("clean build, no cached proof objects")
    for mod in COMMON:
        unit(mod)
    if a.records:
        csv = run(["--run","./Trace.lean","examples"])
        with a.records.open("x",encoding="utf-8",newline="\n") as f:
            f.write(csv)
        say("trace written")
    if a.fast or a.all:
        unit("Fast")
    if not a.fast:
        for mod in KERNEL:
            unit(mod)
        for family in (Family(False), Family(True)):
            hints = Hints(dst,family)
            parts = family.parts
            step = min(a.slice,48) if family.order else a.slice
            def part(i):
                name = family.block(dst,hints,i,step)
                compile_module(name)
                return name
            say("kernel", family.total, "rows,", len(parts),"modules,", a.jobs,"workers, slice",step)
            with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
                futures = [pool.submit(part,i) for i in parts]
                try:
                    for count,job in enumerate(concurrent.futures.as_completed(futures),1):
                        name = job.result()
                        if count%4 == 0 or count == len(parts) or count == 1:
                            say(f"kernel {count}/{len(parts)}",name,"OK")
                except BaseException:
                    for job in futures:
                        job.cancel()
                    raise
            family.assemble(dst)
            unit(family.result)
        unit("Classification")
        result = unit("Final")
        reports = re.findall(r"'Keng\.([^']+)' depends on axioms: \[([^\]]*)\]",result)
        required = {"kengta_maximum","score_with_shortcuts","only_score","mandatory_boundary","forced_split","every_clear",
                    "exactly_28_orders","Order.realized","Packed.complete","Order.order_data",
                    "equality_case","exact_pickups","prefix_506","split_cost","maximum_characterization",
                    "Order.examples_at_cut","Order.recordings_in_list","no_fourteen"}
        if {name for name,_ in reports} != required or any(
                set(deps.split(", ")) - {"propext","Quot.sound"} for _,deps in reports):
            raise RuntimeError("unexpected proof dependencies\n"+result)
        say("audited",len(reports),"theorems in Final")
    if tmp:
        tmp.cleanup()
    say("ALL REQUESTED CHECKS PASSED")

if __name__ == "__main__":
    main()

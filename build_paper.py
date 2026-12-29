"""Rebuild the preprint in a fresh directory and check the final log and PDF."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
paper = root / "paper"
if len(sys.argv) != 2 or not re.fullmatch(r"[a-zA-Z0-9_-]+", sys.argv[1]):
    raise SystemExit("Usage: python -B build_paper.py NEW_NAME")
out = root / "build" / sys.argv[1]
out.mkdir(parents=True, exist_ok=False)
if list(paper.glob("*.aux")) or list(paper.glob("*.out")):
    raise SystemExit("Use a source directory without old auxiliary files.")
# Use a fixed timestamp for reproducibility.
env = dict(os.environ, SOURCE_DATE_EPOCH="1798502400", FORCE_SOURCE_DATE="1")
# pdfTeX otherwise incorporates the absolute output path in the PDF identifier.
identifier = hashlib.sha256((paper / "main.tex").read_bytes()).hexdigest()[:32].upper()
tex = r"\pdftrailerid{<%s> <%s>}\input{main.tex}" % (identifier, identifier)
prev = None
for i in range(1, 5):
    with (out / f"pass{i}.txt").open("wb") as log:
        subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                        "-file-line-error", "-halt-on-error", "-output-directory=" + str(out),
                        "-jobname=main", tex], cwd=paper, env=env, stdout=log, stderr=subprocess.STDOUT,
                       check=True, timeout=90)
    aux = [(out / f"main.{s}").read_bytes() for s in ("aux", "out", "toc")
           if (out / f"main.{s}").is_file()]
    if aux and prev == aux:
        break
    prev = aux
else:
    raise SystemExit("Auxiliary files did not stabilize")
log = (out / "main.log").read_text(encoding="utf-8", errors="replace")
alerts = [line for line in log.splitlines() if re.search(
    r"Warning:|Overfull|Missing character|undefined|Rerun to get|^!", line, re.I)]
if alerts:
    raise SystemExit("\n".join(alerts))
pdf = out / "main.pdf"
subprocess.run(["pdftotext", "-enc", "UTF-8", "-layout", pdf, out / "main.txt"], check=True)
text = (out / "main.txt").read_text(encoding="utf-8")
# amsthm ends each proof with a hollow square, including the \qedhere display.
proofs = (paper / "main.tex").read_text(encoding="utf-8").count(r"\begin{proof}")
if (any(x in text for x in ("??", "\ufffd", "\x00", "\u25a0"))
        or text.count("\u25a1") != proofs or re.search(r"\u25a1[^\S\n]*\S", text)):
    raise SystemExit("Inspect extracted text for missing references or glyphs")
fonts = subprocess.check_output(["pdffonts", pdf]).decode("utf-8")
(out / "fonts.txt").write_text(fonts, encoding="utf-8")
rows = fonts.splitlines()[2:]
if not rows or any("Type 3" in s or not re.search(
        r"\byes\s+(?:yes|no)\s+(?:yes|no)\s+\d+\s+\d+\s*$", s) for s in rows):
    raise SystemExit("Inspect font embedding")
print(i, "passes,", len([p for p in text.split("\f") if p.strip()]), "pages,",
      len(rows), "embedded fonts, no log or extraction alerts")
print(hashlib.sha256(pdf.read_bytes()).hexdigest(), pdf.relative_to(root))

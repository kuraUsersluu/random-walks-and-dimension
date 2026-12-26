"""Build the articles, update their numbered cross-references and copy the PDFs.

Run with Python 3.10 or newer. Both latexmk and xelatex must be on PATH.
The included companions.tex files also permit separate builds of each main.tex.
"""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "source"
PDF = ROOT / "pdf"
TYPES = {
    "thm": "Theorem", "lem": "Lemma", "prop": "Proposition", "cor": "Corollary",
    "ex": "Example", "eq": "equation", "sec": "Section", "subsec": "Section",
    "fig": "Figure", "tab": "Table", "def": "Definition", "rem": "Remark",
    "hyp": "Hypothesis", "app": "Appendix", "clm": "Claim",
}
REFERENCE = re.compile(r"\\paper(ref|cite)\s*\{([\w-]+)\}(?:\s*\{([\w:.-]+)\})?")
AUX_LABEL = re.compile(r"^\\newlabel\{([^}]+)\}\{\{(.*?)\}\{[0-9]+\}\{.*\}\{([^{}]*)\}\{[^}]*\}\}$", re.M)


def all_articles():
    return sorted(f.parent.name for f in SOURCE.glob("*/main.tex"))


def title(slug: str) -> str:
    s = (SOURCE / slug / "main.tex").read_text(encoding="utf-8")
    m = re.search(r"^\\title(?:\[[^\n]*?\])?\{(.+)\}\s*$", s, re.M)
    if not m:
        raise ValueError(f"Missing one-line title in {slug}")
    return m[1]


def dependencies(slug: str) -> dict[str, set[str]]:
    result: dict[str, set[str]] = {}
    for f in (SOURCE / slug).glob("*.tex"):
        if f.name == "companions.tex":
            continue
        for kind, paper, key in REFERENCE.findall(f.read_text(encoding="utf-8")):
            refs = result.setdefault(paper, set())
            if kind == "ref":
                if not key or key.split(":")[0] not in TYPES:
                    raise ValueError(f"Unexpected reference to {paper}, label {key} in {f.name}")
                refs.add(key)
    if slug in result:
        raise ValueError(f"Self-citation with paperref or papercite in {slug}")
    return result


def labels(build: Path, slug: str) -> dict[str, tuple[str, str]]:
    f = build / slug / "main.aux"
    if not f.is_file():
        return {}
    return {k: (number, dest) for k, number, dest in AUX_LABEL.findall(f.read_text(encoding="utf-8"))}


def companion_text(slug: str, build: Path) -> str:
    pdf_title = title(slug).replace("$", "")
    refs = [rf"\hypersetup{{pdftitle={{{pdf_title}}}}}"]
    bib = []
    for paper, keys in sorted(dependencies(slug).items()):
        heading = title(paper)
        definitions = labels(build, paper)
        for key in sorted(keys):
            if key not in definitions:
                raise ValueError(f"{slug} cites missing label {key} from {paper}")
            number, destination = definitions[key]
            if not number or not destination:
                raise ValueError(f"Unnumbered reference in {slug} to {paper} {key}")
            kind = TYPES[key.split(":")[0]]
            if kind == "equation":
                number = f"({number})"
            link = rf"\href{{{paper}.pdf\#{destination}}}{{{kind}~{number}}}"
            refs.append(rf"\expandafter\def\csname companion:{paper}:{key}\endcsname{{{link}}}")
        bib.append(rf"\bibitem{{companion:{paper}}}\href{{{paper}.pdf}}{{\emph{{{heading}}}}}.")
    if bib:
        refs.extend([r"\renewcommand{\companionrefs}{%", *bib, "}"])
    return "\n".join(refs) + "\n"


def compile_article(build: Path, slug: str):
    folder = build / slug
    folder.mkdir(parents=True, exist_ok=True)
    print(f"Building {slug}", flush=True)
    cmd = ["latexmk", "-xelatex", "-interaction=nonstopmode", "-halt-on-error",
           "-file-line-error", f"-outdir={folder.as_posix()}", "main.tex"]
    p = subprocess.run(cmd, cwd=SOURCE / slug, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (folder / "latexmk.txt").write_bytes(p.stdout)
    if p.returncode or not (folder / "main.pdf").exists():
        print(p.stdout.decode("utf-8", errors="replace")[-3500:])
        raise RuntimeError(f"Build failed for {slug}")


def verify(build: Path, slug: str):
    log = (build / slug / "main.log").read_text(encoding="utf-8", errors="replace")
    flags = [r"undefined references", r"undefined citations", r"multiply defined",
             r"(?:Citation|Reference).*undefined", r"Rerun to get cross-references right"]
    if re.search("|".join(flags), log, re.I):
        raise RuntimeError(f"Unresolved references in {slug}")
    for line in log.splitlines():
        if "Overfull " in line or "Warning:" in line:
            print(slug, line)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--build-dir", type=Path, default=ROOT / ".build")
    options = cli.parse_args()
    build = options.build_dir.resolve()
    for exe in ("latexmk", "xelatex"):
        if not shutil.which(exe):
            sys.exit(f"{exe} is required on PATH")
    slugs = all_articles()
    for slug in slugs:
        if not (SOURCE / slug / "companions.tex").is_file():
            (SOURCE / slug / "companions.tex").touch()
        compile_article(build, slug)
    for _ in range(6):
        changed = []
        for slug in slugs:
            f = SOURCE / slug / "companions.tex"
            text = companion_text(slug, build)
            if f.read_text(encoding="utf-8") != text:
                f.write_text(text, encoding="utf-8", newline="\n")
                changed.append(slug)
        if not changed:
            break
        for slug in changed:
            compile_article(build, slug)
    else:
        raise RuntimeError("Companion references did not stabilize")
    for slug in slugs:
        verify(build, slug)
    PDF.mkdir(exist_ok=True)
    for slug in slugs:
        shutil.copyfile(build / slug / "main.pdf", PDF / f"{slug}.pdf")
    print(f"Built {len(slugs)} documents.")


if __name__ == "__main__":
    main()

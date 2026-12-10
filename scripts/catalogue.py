"""Regenerate or check the bilingual catalogue and its manuscript pairings."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = {
    "一般性结果": "General results",
    "有限区间证明": "Finite intervals",
    "有限博弈": "Finite games",
    "条件归约": "Conditional reductions",
    "既有结果的形式化改写": "Formalizations of known results",
}


def render(entries):
    modules = {r["module"] for r in entries}
    if len(modules) != len(entries):
        raise ValueError("Duplicate module in catalogue.json")
    for directory, extension in (("lean/Proofs", "lean"), ("preprints/zh", "tex"),
                                 ("preprints/zh", "pdf"), ("preprints/en", "tex"),
                                 ("preprints/en", "pdf")):
        actual = {p.stem for p in (ROOT / directory).glob(f"*.{extension}")}
        if actual != modules:
            raise ValueError(f"{directory}/*.{extension}: missing {modules-actual}, extra {actual-modules}")
    unknown = {r["section"] for r in entries} - SECTIONS.keys()
    if unknown:
        raise ValueError(f"Unknown sections: {unknown}")
    problems = len({r["source"] for r in entries})
    lines = ["# 证明目录 · Catalogue", "", "[中文首页](README.md) · [English home](README.en.md)", "",
             f"{len(entries)} 份 Lean 文件，涉及 {problems} 道原题。中英文稿使用相同的命题和公式编号。",
             f"Each of the {len(entries)} Lean files has two separately typeset editions. "
             f"The collection covers {problems} source problems.", ""]
    for zh, en in SECTIONS.items():
        group = [r for r in entries if r["section"] == zh]
        if not group:
            continue
        lines.extend([f"## {zh} · {en}", "",
                      "| 题目与结论 · Result | 中文 | English | Lean | 来源 · Sources |",
                      "| --- | --- | --- | --- | --- |"])
        for r in group:
            module = r["module"]
            title = f"**{r['title']}**<br>{r['title_en']}"
            scope = f"{r['result']}<br>{r['result_en']}"
            editions = [f"[PDF](preprints/{lang}/{module}.pdf) · [TeX](preprints/{lang}/{module}.tex)"
                        for lang in ("zh", "en")]
            label = ("OEIS " if r["problem"].startswith("A") else "") + r["problem"]
            sources = f"[{label}]({r['source']}) · [提交版本 / Snapshot]({r['archive']})"
            if fork_pr := r.get("left_fork_pr"):
                sources += f" · [个人 Left 分叉 PR / Left fork PR]({fork_pr})"
            if submission := r.get("upstream_submission"):
                sources += f" · [上游 PR / Upstream PR]({submission['pr']})"
            if review := r.get("upstream_review"):
                sources += f" · [官方反例报告 / Obstruction report]({review})"
            if note := r.get("team_note"):
                sources += f" · [工作笔记 / Team note #{note['id']}]({note['problem']})"
            if proposal := r.get("upstream_proposal"):
                sources += f" · [官方开放题提案 / Official problem proposal]({proposal['pr']})"
            if related := r.get("related_research_submission"):
                sources += f" · [相关研究 PR / Related research PR]({related['pr']})"
            lines.append(f"| {title}<br>{scope} | {editions[0]} | {editions[1]} | "
                         f"[.lean](lean/Proofs/{module}.lean) | {sources} |")
        lines.append("")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check without rewriting CONTENTS.md")
    args = parser.parse_args()
    entries = json.loads((ROOT / "catalogue.json").read_text())
    expected = render(entries)
    contents = ROOT / "CONTENTS.md"
    if args.check:
        if not contents.is_file() or contents.read_text() != expected:
            raise SystemExit("CONTENTS.md is out of date. Run python3 scripts/catalogue.py.")
        print(f"Verified the catalogue and all five artifacts for each of {len(entries)} entries.")
    else:
        contents.write_text(expected)


if __name__ == "__main__":
    main()

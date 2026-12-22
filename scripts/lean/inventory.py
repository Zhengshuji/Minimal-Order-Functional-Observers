"""Inventory active results and detect changes to review candidates."""
from pathlib import Path
import json
import re
import hashlib
import argparse

root = Path(__file__).resolve().parents[2]
q = root / 'lean/Q1'
index = root / 'lean/docs/results.json'
report = index.with_name('Lean盘点.md')
args = argparse.ArgumentParser()
args.add_argument('--write', action='store_true', help='refresh review snapshot')
options = args.parse_args()
rows = json.loads(index.read_text(encoding='utf8'))['results']
reg = {q/r['branch']/r['folder']: r for r in rows}
docs = sorted((root/'docs/成果').glob('[0-9][0-9]_*/[0-9]*/*.*.*_*.md'))
folders = {}
for d in q.glob('Section*/Subsection*/R??_??_??_*'):
    if any(d.rglob('*.lean')) and not d.parent.name.startswith('Subsection00'):
        folders.setdefault(d.name[1:9].replace('_','.'), []).append(d)
files = {'.'.join(p.relative_to(q.parent).with_suffix('').parts): p
         for p in q.rglob('*.lean')}
sources = {k:p.read_text(encoding='utf-8-sig') for k,p in files.items()}
def closure(start):
    todo = [start]
    seen = set()
    while todo:
        k = todo.pop()
        if k in seen or k not in sources:
            continue
        seen.add(k)
        todo.extend(re.findall(r'(?m)^(?:public )?import (Q1[.\w]+)',sources[k]))
    return seen

reachable = closure('Q1.All')
lines = ['# 当前正文与 Lean 对照','',
         '由 scripts/lean/inventory.py 生成。入口指 Q1.All 静态可达。声明数仅计 Result 自身文件中行首常见声明，含定义和辅助项。登记按目录和编号匹配，未核对语义。摘要覆盖正文、登记项、Main 的本地导入闭包与工具链配置，仅供复核变更。','',
         '|正文|登记|声明数|入口|候选 SHA-256|','|---|---|---:|---|---|']
counts = {}
ids = set()
for doc in docs:
    i = doc.name[:8]
    assert re.fullmatch(r'\d\d\.\d\d\.\d\d',i) and i not in ids, doc
    ids.add(i)
    matches = folders.get(i,[])
    assert len(matches)<=1, matches
    status, num, entry, stamp = '无目录',0,'—',''
    if matches:
        d = matches[0]
        r = reg.get(d)
        status = r['status'] if r and r['id']==i else '未匹配'
        prefix = '.'.join(d.relative_to(q.parent).parts)+'.'
        main = prefix+'Main'
        entry = '是' if main in reachable else ('否' if main in files else '缺 Main')
        num = sum(len(re.findall(r'(?m)^(?:(?:noncomputable|private|protected) )*(?:def|theorem|lemma|structure|inductive|abbrev|instance)\b',s))
                  for k,s in sources.items() if k.startswith(prefix))
        if status=='complete' and not r['missing'] and num and main in files:
            h = hashlib.sha256(json.dumps(r,sort_keys=True).encode())
            for p in [doc,q.parent/'lean-toolchain',q.parent/'lake-manifest.json',q.parent/'lakefile.toml'] + sorted(files[k] for k in closure(main)):
                h.update(p.relative_to(root).as_posix().encode()+b'\0')
                h.update(hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).digest())
            stamp = h.hexdigest()
    a = counts.setdefault(i[:2],[0]*6)
    for j,v in enumerate([True,status=='complete',status=='partial',status=='未匹配',status=='无目录',entry=='是']):
        a[j]+=v
    lines.append(f'|{doc.stem}|{status}|{num}|{entry}|{stamp}|')
print('章 总数 complete partial 未匹配 无目录 可达')
for section,a in counts.items():
    print(section,*a)
print('无同号正文',sorted(set(folders)-ids))
body = '\n'.join(lines)+'\n'
if options.write:
    report.write_text(body,encoding='utf8')
elif not report.exists() or body!=report.read_text(encoding='utf8'):
    raise SystemExit('盘点变化，请核对差异后更新快照')


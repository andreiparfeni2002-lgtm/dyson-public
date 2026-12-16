"""Rewrite the "Unproved statements" section of each module docstring.

Run from the root of the repository: `python3 scripts/update_unproved_lists.py`.
The files are read and written as UTF-8, whatever the default encoding of the platform.
The section lists the theorems of the file whose proof is `sorry`, and is removed from a file
that has none. Run it whenever a `sorry` is added or closed.
"""
import re,glob,textwrap
for f in sorted(glob.glob('Dyson/**/*.lean',recursive=True)):
    s=open(f,encoding='utf-8').read()
    L=s.split('\n')
    names=[]
    ns=[]  # crude namespace tracking
    cur=None
    for i,l in enumerate(L):
        m=re.match(r'^namespace (\S+)',l)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'^end (\S+)',l)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        m=re.match(r'^(?:protected |private )?(?:theorem|lemma) (\S+)',l)
        if m: cur=m.group(1)
        # a proof that is `sorry`, on a line of its own or after `:= by` on the last line
        code=l.split('--')[0]
        if cur and re.search(r'(^|[\s(])sorry\s*$',code):
            full=cur
            if cur.startswith('_root_.'): full=cur[len('_root_.'):]
            else: full='.'.join(ns+[cur])
            names.append(full); cur=None
    # remove old section
    s=re.sub(r'\n## Unproved statements\n.*?(?=\n## |\n-/)', '', s, flags=re.S)
    if names:
        body="\n## Unproved statements\n\nThe following are stated here and their proofs are `sorry`:\n"+ "\n".join(textwrap.fill("`"+n+"`", width=96, initial_indent="* ", subsequent_indent="  ",
            break_long_words=False, break_on_hyphens=False) for n in names)+"\n"
        m=re.search(r'/-!.*?-/', s, re.S)
        doc=m.group(0)
        if '\n## References' in doc:
            doc2=doc.replace('\n## References', body+'\n## References',1)
        else:
            doc2=doc[:-2].rstrip('\n')+'\n'+body+'-/'
        s=s.replace(doc,doc2,1)
    open(f,'w',encoding='utf-8').write(s)
    if names: print(f.split('Dyson/')[-1], len(names))

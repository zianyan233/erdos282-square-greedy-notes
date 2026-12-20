"""Extract the type (no proof) from hash-pinned comparator source for the Lean audit."""
import hashlib
import pathlib
import re
import sys
import urllib.request

rev = 'd8a83e95f2784780115951f4e26343f0de305676'
base = f'https://raw.githubusercontent.com/openai/math/{rev}/lean/ComparatorChallenges/'
pinned = {
    'EffectiveABC': '6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87',
    'SharpHigherABC': '7be493e05e8b2224ef672cb71fcb61e55343137a2ecf2f648333ece9fe5c5eef',
    'TruncatedVojta': '03c54718f7ad5247f78a469b6d5a79346bc9f889d21427e86c32ffe1a0df5ab1'
}

def read(name):
    for pref in ('sq2_', 'sq3_'):
        p=pathlib.Path('/tmp') / (pref+name+'.lean')
        if p.is_file():
            data=p.read_bytes()
            if hashlib.sha256(data).hexdigest()==pinned[name]:
                break
    else:
        data=urllib.request.urlopen(base+name+'.lean', timeout=30).read()
    assert hashlib.sha256(data).hexdigest()==pinned[name]
    print(name, pinned[name])
    return data.decode()

print('Comparator source revision',rev)
sources={n:read(n) for n in pinned}
e=sources['EffectiveABC']
defs=re.findall('^(?:noncomputable )?def (?:radical|eta|wittLength|digitCount|heightThreshold|cutoff) .*$',e,re.M)
assert len(defs)==6
sign=e.split('theorem explicit_abc_bound ',1)[1].split(' := by',1)[0]
args, typ=sign.split(' :\n',1)
args=re.sub(r"\((hδ|ha|hb|hadd|hcop) :",r"(_\1 :",args)
out='\nnamespace InterfaceCheck\n'+'\n'.join(defs)+'\n'
out+=f'def Statement : Prop := ∀ {args},\n{typ}\n'
out+='example : OMA.ReturnABC.EffectiveABC = Statement := rfl\nend InterfaceCheck\n'
assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx)\b',out)
pathlib.Path(sys.argv[1]).write_text(out)

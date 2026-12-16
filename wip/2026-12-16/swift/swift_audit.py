from pathlib import Path
names=[]
for name in Path("PentaTollSwiftFiles").read_text().split():
 path=Path("Rule30")/(name+".lean")
 scope=[]
 for line in path.read_text().splitlines():
  if line.startswith("namespace "):scope.append(line.split()[1])
  if line.startswith("end "):scope.pop()
  if line.startswith("theorem "):names.append('.'.join(scope+[line.split()[1]]))
print(len(names))
Path("penta-toll-swift-audit.lean").write_text(''.join(f'#print axioms {n}\n' for n in names))

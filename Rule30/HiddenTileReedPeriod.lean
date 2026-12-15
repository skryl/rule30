import Rule30.HiddenTileReedWall

/-! The delayed reset is a finite part of the initial row. A
common period of 728 sites begins at site negative 24221. -/
namespace Rule30.HiddenTile.Reed

def jump (z : Nat × Nat) : Nat → Nat × Nat
  | 0 => z
  | n+1 => predecessor (jump z n)
def blocks : Nat → Nat × Nat
  | 0 => init
  | n+1 => let z:=blocks n; if z.1=0 then jump (0,z.2) 140 else jump z 140

theorem joined (j k : Nat) : jump (column j) k=column (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [jump,ih,show j+(k+1)=j+k+1 by omega,column]

theorem blocked (n : Nat) : blocks n=column (140*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,ih,Nat.mul_succ,←joined]
    split
    · rename_i h
      rw [←h]
    rfl

def pad (x : Nat) := x*((2^4242-1)/(2^14-1))%2^4239
def anchor := (pad 0x3ca3,pad 0x14bd)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem arrived : column 24220=anchor := by
  rw [show 24220=140*173 by decide,←blocked]
  decide +kernel

set_option maxRecDepth 5000 in
theorem returns : column (24220+728)=column 24220 := by
  rw [←joined,arrived]
  decide +kernel

theorem repeats (i : Nat) : column (24220+i+728)=column (24220+i) := by
  induction i with
  | zero => exact returns
  | succ n ih =>
    rw [show 24220+(n+1)+728=24220+n+728+1 by omega,column,ih,
      show 24220+(n+1)=24220+n+1 by omega,column]

def left : Period := ⟨List.ofFn (fun i : Fin 728 => west 0 (24220+i.val)),
  by rw [List.length_ofFn];decide⟩

theorem wrapped (n : Nat) : column (24220+n%728)=column (24220+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<728
    · rw [Nat.mod_eq_of_lt l]
    have q := ih (n-728) (by omega)
    rw [show (n-728)%728=n%728 by omega] at q
    rw [q,←repeats (n-728),show 24220+(n-728)+728=24220+n by omega]

theorem exterior (n : Nat) : left.read n=west 0 (24220+n) := by
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,west,wrapped]

def row (z : Nat) (i : Int) :=
  if i<0 then west 0 (-1-i).toNat else z.testBit i.toNat

theorem row.western (z : Nat) : West (row z) 0 := by
  intro n
  rw [row,if_pos (by omega),show (-1-(-1-↑n:Int)).toNat=n by omega]

theorem row.reads (z n : Nat) : Acorn.Reads (row z) n z := by
  intro i _
  rw [row,if_neg (by omega),show (↑i:Int).toNat=i by omega]

def code (f : List Bool → Nat) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start _ := -24220
  data v := List.ofFn fun i : Fin (24220+(f v).log2+1) => row (f v) (-24220+↑i.val)

theorem encoded (f : List Bool → Nat) (v : List Bool) :
    (code f).row v=row (f v) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [exterior,row,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (-24220:Int)+↑(i-(-24220)).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have r : f v<2^i.toNat :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  rw [row,if_neg (by omega),Nat.testBit_lt_two_pow r]
  simp [Period.read]

end Rule30.HiddenTile.Reed

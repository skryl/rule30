import Rule30.HiddenTileHollyFourPeriod

/-! Four instructions on the same moving queue. The newly written bit
can be low, high, the newest stored bit, or its complement. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo

abbrev Op := Fin 4

def code (i : Nibble) : Nibble :=
  [14,15,12,1,10,11,0,5,6,7,4,9,2,3,8,13][i.val]!
def low (i : Nibble) := i.val.testBit 0
def append (o : Op) (i : Nibble) : Bool :=
  [false,!low i,low i,true][o.val]!
def shift (i : Nibble) (b : Bool) : Nibble :=
  ⟨(2*i.val+b.toNat)%16,Nat.mod_lt _ (by decide)⟩
def next (o : Op) (i : Nibble) := shift i (append o i)
def spins (n : Nat) := List.replicate n 431285
def keys (o : Op) : List Nat :=
  [[96070]++spins 17++[188823]++spins 31,
   spins 5++[327498]++spins 15++[377524]++spins 28,
   spins 2++[96070]++spins 16++[435930]++spins 30,
   [96070]++spins 16++[336156]++spins 32][o.val]!
def Held (x y : Row) (i : Nibble) := Store x y (code i)
def deck (o : Op) (y : Row) := batch (keys o) y

set_option maxRecDepth 6000
set_option maxHeartbeats 240000000

theorem size (o : Op) : (keys o).length=50 := by decide +revert +kernel

theorem safe (o : Op) : (keys o).all guard=true := by
  have a : guard 431285=true := by have h:=advanceSafe;simpa [advance] using h
  have b : guard 96070=true := by decide +kernel
  have c : guard 188823=true := by decide +kernel
  have d : guard 327498=true := by decide +kernel
  have e : guard 377524=true := by decide +kernel
  have f : guard 435930=true := by decide +kernel
  have g : guard 336156=true := by decide +kernel
  have h : ∀k, (spins k).all guard=true := by intro;simp [spins,a]
  have u : o=0 ∨ o=1 ∨ o=2 ∨ o=3 := (by decide : ∀o : Op,o=0 ∨ o=1 ∨ o=2 ∨ o=3) _
  rcases u with rfl|rfl|rfl|rfl <;>
    simp [keys,h,b,c,d,e,f,g,show (0 : Op).val=0 by decide,show (1 : Op).val=1 by decide,
      show (2 : Op).val=2 by decide,show (3 : Op).val=3 by decide]

end Rule30.HiddenTile.Holly.Home.Four.Fifo

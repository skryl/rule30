import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunchPath
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareSubtract

/-! Two additional literal operands can be placed arbitrarily far
west. They travel east while the first comparison result travels
west. The western exterior and the controller are unchanged. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

def selectorAt (n : Nat) : Int := -182-24*↑n

def row (s d b : Bool) (n : Nat) : Row := fun z =>
  if z=selectorAt n then !d else if z=selectorAt n-1 then !b else seed s z

def ticks (n : Nat) := 107+12*n

def site (n : Nat) : Int := -74-12*↑n

def gap (n : Nat) := 68+12*n

def moving (n t : Nat) : Int := selectorAt n+35+↑t

theorem starts (s d b : Bool) (n : Nat) :
    installed (row s d b n) 0 (state s) := by
  intro j
  rw [row,if_neg (by unfold selectorAt;omega),if_neg (by unfold selectorAt;omega)]
  exact loaded s j

theorem untouched (s d b : Bool) (n : Nat) :
    agrees (row s d b n) (seed s) (selectorAt n+1) := by
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega)]

theorem exteriors (s d b : Bool) (n : Nat) :
    (∀z,z<selectorAt n-1 → row s d b n z=wind (-109-z).toNat) ∧
    (∀z,20≤z → row s d b n z=false) := by
  constructor
  · intro z h
    rw [row,if_neg (by omega),if_neg (by omega),west _ _ (by unfold selectorAt at h;omega)]
  intro z h
  rw [untouched s d b n z (by unfold selectorAt;omega),east _ _ h]

theorem independent (s d b s' d' b' : Bool) (n : Nat) :
    row s d b n 0=s ∧ row s d b n (selectorAt n)=(!d) ∧
      row s d b n (selectorAt n-1)=(!b) ∧
      ∀z,z≠0 → z≠selectorAt n → z≠selectorAt n-1 →
        row s d b n z=row s' d' b' n z := by
  refine ⟨(Timer.loaded (starts _ _ _ _)).2.1,?_,?_,?_⟩
  · rw [row,if_pos rfl]
  · rw [row,if_neg (by omega),if_pos rfl]
  intro z a l r
  rw [row,row,if_neg l,if_neg r,if_neg l,if_neg r]
  cases s <;> cases s' <;> first | rfl | exact pin z a | exact (pin z a).symm

private def code (d b : Bool) : Nat :=
  0xb86a97b86a97b86a94 + (if d then 0 else 2) + (if b then 0 else 1)

private theorem check : ∀d b : Bool, ∀j : Fin 72,
    (code d b).testBit j.val=
      if j.val=1 then !d else if j.val=0 then !b else wind (74-j.val) := by
  decide +kernel

private theorem marked (s d b : Bool) (n : Nat) :
    Packet.Has (row s d b n) (selectorAt n-1) 72 (code d b) := by
  intro j h
  have g := check d b ⟨j,h⟩
  dsimp only at g
  rw [g,row]
  by_cases a : j=1
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a,if_neg (show selectorAt n-1+↑j≠selectorAt n by omega)]
  by_cases e : j=0
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega),west _ _ (by unfold selectorAt;omega),wind,wind]
  congr 1
  unfold selectorAt
  omega

private theorem entered : ∀d b : Bool,
    ((Packet.evolve (code d b) 35).testBit 0,(Packet.evolve (code d b) 35).testBit 1)=
      (b ^^ d,d) := by decide +kernel

theorem launch (s d b : Bool) (n : Nat) :
    let x := Rule30.run (row s d b n) 35
    x (moving n 0-1)=(b ^^ d) ∧ x (moving n 0)=d := by
  have g := (marked s d b n).after (m:=2) 35 (by decide)
  have h := g 0 (by decide)
  have q := g 1 (by decide)
  rw [show selectorAt n-1+↑(35:Nat)+↑(0:Nat)=moving n 0-1 by unfold moving;omega] at h
  rw [show selectorAt n-1+↑(35:Nat)+↑(1:Nat)=moving n 0 by unfold moving;omega] at q
  exact ⟨h.symm.trans (congrArg Prod.fst (entered d b)),
    q.symm.trans (congrArg Prod.snd (entered d b))⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

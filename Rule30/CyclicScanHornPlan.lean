import Rule30.CyclicScanHornMoves

/-! The common instruction stream depends only on the two initial lengths. Both bits are carried to the branch. The same later moves compare the empty, surviving and still delayed packets. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def stage (p q j : Nat) : Move :=
  if j=0 then .b else if j=1 then .a else if j+1<early p q then .stay
  else if j+1=early p q then .branch else if j+1=late p q then .endGap else .loop

def odd (n : Nat) := decide (n%2=1)
def tail (p q : Nat) (a b : Bool) (j : Nat) : Phase :=
  if j<boundary p q b then waitingFor a else final a (odd (j-boundary p q b))

def label (p q : Nat) (a b : Bool) (j : Nat) : Phase :=
  if j=0 then initial a b else if j=1 then middle a b else
    if j<early p q then register a b else tail p q a b j

theorem dates (p q : Nat) : 4≤early p q ∧ early p q<late p q := by
  unfold late early second first
  omega

theorem parity (j : Nat) : odd (j+1)=(!odd j) := by
  rw [odd,odd,Bool.eq_iff_iff]
  simp
  omega

theorem enters (p q : Nat) (a b : Bool) :
    tail p q a b (early p q)=selected a b := by
  cases b
  · simp [tail,boundary,selected,odd]
  simp [tail,boundary,selected,(dates p q).2]

theorem changes (p q : Nat) (a b : Bool) {j : Nat} (h : early p q≤j) :
    applyMove (if j+1=late p q then .endGap else .loop) (tail p q a b j)=tail p q a b (j+1) := by
  by_cases t : boundary p q b≤j
  · have r : ¬j<boundary p q b := by omega
    have s : ¬j+1<boundary p q b := by omega
    simp only [tail,if_neg r,if_neg s,show j+1-boundary p q b=j-boundary p q b+1 by omega,parity]
    split
    · exact (continuing _ _).2
    exact (continuing _ _).1
  have e : boundary p q b=late p q := by
    cases b
    · rw [boundary,if_neg (by decide)] at t
      omega
    rfl
  have r : j<late p q := by omega
  simp only [tail,e,if_pos r]
  by_cases d : j+1=late p q
  · simp only [d,if_pos rfl,if_neg (Nat.lt_irrefl _),Nat.sub_self]
    exact (retention a).2
  rw [if_neg d,if_pos (show j+1<late p q by omega)]
  exact (retention a).1

theorem next (p q : Nat) (a b : Bool) (j : Nat) :
    applyMove (stage p q j) (label p q a b j)=label p q a b (j+1) := by
  have d := dates p q
  by_cases x : j=0
  · subst j
    exact (birth _ _).1
  by_cases y : j=1
  · subst j
    simp only [stage,label,if_neg (by decide : ¬(1:Nat)=0),if_pos rfl,
      if_neg (by decide : ¬(1+1:Nat)=0), if_neg (by decide : ¬(1+1:Nat)=1),
      if_pos (show 1+1<early p q by omega)]
    exact (birth a b).2
  have c : ¬j+1=0 := by omega
  have f : ¬j+1=1 := by omega
  simp only [stage,label,if_neg x,if_neg y,if_neg c,if_neg f]
  by_cases g : j+1<early p q
  · rw [if_pos g,if_pos (show j<early p q by omega),if_pos g]
    exact (kept _ _).1
  rw [if_neg g,if_neg g]
  by_cases e : j+1=early p q
  · rw [if_pos e,if_pos (show j<early p q by omega),e,enters]
    exact (kept _ _).2
  rw [if_neg e,if_neg (show ¬j<early p q by omega)]
  exact changes _ _ _ _ (by omega)

end Rule30.CyclicScan.Horn

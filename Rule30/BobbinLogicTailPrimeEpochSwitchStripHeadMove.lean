import Rule30.BobbinLogicTailPrimeEpochSwitchStripHead

/-! Four possible return paths after the two-pair clearance. -/
namespace Rule30.WriteChain.Strip.Head

inductive Path where
  | stop
  | one
  | turn
  | two
deriving Repr, DecidableEq

def Fits (w : Word) : Path → Prop
  | .stop => atBit w 2=true
  | .one => atBit w 2=false ∧ atBit w 3=false ∧ atBit w 4=false
  | .turn => atBit w 2=false ∧ atBit w 3=true
  | .two => atBit w 2=false ∧ atBit w 3=false ∧ atBit w 4=true ∧ atBit w 5=false

def extra : Path → Nat × Nat
  | .stop => (1,0)
  | .one => (1,1)
  | .turn => (2,1)
  | .two => (2,2)

variable {w : Word}

private theorem follows (a : atBit w 0=true) (b : atBit w 1=false) (c : atBit w 2=false) :
    let z := pad (skip w-1) (tick w)
    atBit z 0=atBit w 3 ∧ atBit z 1=(atBit w 3 || atBit w 4) := by
  have j : pad (skip w) (tick w)=raw true w := join _
  have p := (chooses w).mpr (Or.inr ⟨a,b,c⟩)
  rw [show skip w=skip w-1+1 by omega] at j
  have e (i : Nat) : atBit (pad (skip w-1) (tick w)) i=atBit (raw true w) (i+2) := by
    rw [←j]
    rfl
  simp only [e,atRaw,atBit,b,c]
  cases atBit w 3 <;> cases atBit w 4 <;> decide

private theorem turnTwice (m : normal w) (a : atBit w 0=true) (b : atBit w 1=false)
    (h : Fits w .two) : Hit w 2 2 := by
  have s : skip w=2 := by
    have p := follows a b h.1
    dsimp only at p
    rw [h.2.1,h.2.2.1] at p
    have l := cap m
    have r : normal (tick w) := clean _
    by_cases t : skip w=2
    · exact t
    rw [show skip w-1=0 by omega] at p
    exact False.elim (r.miss.elim (fun q => q p.1) (fun q => q p.2))
  have y (j : Nat) : atBit (tick w) j=atBit (raw true w) (j+4) := by
    have p : pad (skip w) (tick w)=raw true w := join _
    rw [s] at p
    rw [←p]
    rfl
  have u : atBit (tick w) 0=true := by rw [y,atRaw,atBit,h.2.1,h.2.2.1];rfl
  have q : skip (tick w)=0 := by
    apply Nat.eq_zero_of_not_pos
    rw [chooses,u,y 1,y 2]
    simp only [atRaw,atBit,h.2.2.1,h.2.2.2]
    cases atBit w 6 <;> cases atBit w 7 <;> decide
  exact (held u q).before u s

theorem follow (m : normal w) (a : atBit w 0=true) (b : atBit w 1=false)
    {p : Path} (h : Fits w p) : Hit w (extra p).1 (extra p).2 := by
  cases p with
  | stop =>
    have e : atBit w 2=true := h
    exact held a (by apply Nat.eq_zero_of_not_pos;simp [chooses,a,e])
  | one =>
    have e := follows a b h.1
    dsimp only at e
    rw [h.2.1,h.2.2] at e
    have l := (chooses w).mpr (Or.inr ⟨a,b,h.1⟩)
    have q : skip w-1=0 := by
      cases r : skip w-1 with
      | zero => rfl
      | succ n => rw [r] at e;exact Bool.noConfusion e.2
    rw [q] at e
    exact hit e (by change skip w=1;omega)
  | turn =>
    have e := follows a b h.1
    dsimp only at e
    rw [h.2] at e
    have l := (chooses w).mpr (Or.inr ⟨a,b,h.1⟩)
    have q : skip w-1=0 := by
      cases r : skip w-1 with
      | zero => rfl
      | succ n => rw [r] at e;exact Bool.noConfusion e.1
    rw [q] at e
    have k : skip w=1 := by omega
    exact (high (w:=tick w) e.1 e.2).before e.1 k
  | two => exact turnTwice m a b h

end Rule30.WriteChain.Strip.Head

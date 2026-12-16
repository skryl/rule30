import Rule30.PentaSlantSweep

/-! Two alternating runs of high phases meeting at a repeated digit
retain that shape forever. Their lengths are rounded halves. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def alt (x : Bool) : Nat → Word
  | 0 => []
  | a+1 => x::alt (!x) a

def kept (x : Bool) (a : Nat) := (a+(!x).toNat)/2
def skipped (x : Bool) (a : Nat) := (a+x.toNat)/2
def endPhase (q x : Bool) (a : Nat) := q ^^ phase (skipped x a)
def opposite (x : Bool) (a : Nat) := (!x) ^^ phase a

theorem pair (q x : Bool) : Flow q [x,!x] (!q) [x ^^ q] := by
  cases x
  · simpa using (Flow.low q).join (Flow.high q)
  simpa using (Flow.high q).join (Flow.low (!q))

theorem runFlow (q x : Bool) (a : Nat) :
    Flow q (alt x a) (endPhase q x a) (alt (x ^^ q) (kept x a)) := by
  match a with
  | 0 => cases x <;> cases q <;> exact Flow.empty _
  | 1 =>
    cases x <;> cases q <;> first | exact Flow.low _ | exact Flow.high _
  | a+2 =>
    have h := (pair q x).join (runFlow (!q) x a)
    rw [show alt x (a+2)=[x,!x]++alt x a by simp [alt],
      show kept x (a+2)=kept x a+1 by unfold kept;omega,alt,
      show endPhase q x (a+2)=endPhase (!q) x a by
        rw [endPhase,endPhase,show skipped x (a+2)=skipped x a+1 by unfold skipped;omega,later]
        cases q <;> simp,
      show (!(x ^^ q))=(x ^^ (!q)) by cases x <;> cases q <;> rfl]
    exact h

def runs (x : Bool) (a b : Nat) := alt x a++alt (opposite x a) b
def first (x : Bool) (a b : Nat) := x ^^ phase (a+b)
def left (x : Bool) (a : Nat) := kept x a
def right (x : Bool) (a b : Nat) := kept (opposite x a) b

theorem move (x : Bool) (a b : Nat) :
    Flow (phase (a+b)) (runs x a b) (phase (left x a+right x a b))
      (runs (first x a b) (left x a) (right x a b)) := by
  let q := phase (a+b)
  let y := opposite x a
  have h := (runFlow q x a).join (runFlow (endPhase q x a) y b)
  have ca : skipped x a+kept x a=a := by
    unfold skipped kept;cases x <;> simp <;> omega
  have cb : skipped y b+kept y b=b := by
    unfold skipped kept;cases y <;> simp <;> omega
  have sum (i j : Nat) : phase (i+j)=(phase i ^^ phase j) := by
    by_cases g : i%2=1 <;> by_cases f : j%2=1 <;> simp [phase,g,f] <;> omega
  have e : endPhase (endPhase q x a) y b=phase (kept x a+kept y b) := by
    have law (b c d e : Bool) : ((((b ^^ c) ^^ (d ^^ e)) ^^ b) ^^ d)=(c ^^ e) := by
      decide +revert
    rw [endPhase,endPhase,show q=(phase a ^^ phase b) from sum a b,
      show phase a=(phase (skipped x a) ^^ phase (kept x a)) by rw [←sum,ca],
      show phase b=(phase (skipped y b) ^^ phase (kept y b)) by rw [←sum,cb],sum]
    exact law ..
  have f : (y ^^ endPhase q x a)=opposite (x ^^ q) (kept x a) := by
    have law (x q b c : Bool) : (((!x) ^^ (b ^^ c)) ^^ (q ^^ b))=((!(x ^^ q)) ^^ c) := by
      decide +revert
    rw [show y=((!x) ^^ phase a) by rfl,endPhase,opposite,
      show phase a=(phase (skipped x a) ^^ phase (kept x a)) by rw [←sum,ca]]
    exact law ..
  rw [e,f] at h
  exact h

end Rule30.Penta.Slant

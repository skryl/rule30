import Rule30.PentaSlantSource

/-! If the phase of the write pointer differs by one from the parity
of the number of highs, halving preserves a residue test modulo three. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def reverseFirst (x : Bool) (a b : Nat) := x ^^ (!phase (a+b))

theorem turned (x : Bool) (a b : Nat) :
    Flow (!phase (a+b)) (runs x a b) (!phase (left x a+right x a b))
      (runs (reverseFirst x a b) (left x a) (right x a b)) := by
  let q := !phase (a+b)
  let y := opposite x a
  have h := (runFlow q x a).join (runFlow (endPhase q x a) y b)
  have ca : skipped x a+kept x a=a := by
    unfold skipped kept;cases x <;> simp <;> omega
  have cb : skipped y b+kept y b=b := by
    unfold skipped kept;cases y <;> simp <;> omega
  have sum (i j : Nat) : phase (i+j)=(phase i ^^ phase j) := by
    by_cases g : i%2=1 <;> by_cases f : j%2=1 <;> simp [phase,g,f] <;> omega
  have e : endPhase (endPhase q x a) y b= !phase (kept x a+kept y b) := by
    have law (b c d e : Bool) : (((!((b ^^ c) ^^ (d ^^ e))) ^^ b) ^^ d)=(!(c ^^ e)) := by
      decide +revert
    rw [endPhase,endPhase,show q=(!(phase a ^^ phase b)) by rw [←sum],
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

def third (x : Bool) (a b : Nat) : Prop :=
  b%3=(a+if x then 1 else 2)%3

theorem preserved (x : Bool) (a b : Nat) :
    third (reverseFirst x a b) (left x a) (right x a b) ↔ third x a b := by
  by_cases h : a%2=1 <;> by_cases g : (a+b)%2=1 <;> cases x <;>
    simp [third,reverseFirst,left,right,kept,opposite,phase,h,g] <;> omega

def Odd (w : Word) (x : Bool) (a b : Nat) :=
  ∃ k, Present w k (!phase (a+b)) (runs x a b)

theorem Odd.step {w : Word} {x : Bool} {a b : Nat} (h : Odd w x a b) :
    Odd w (reverseFirst x a b) (left x a) (right x a b) := by
  obtain ⟨k,p⟩ := h
  exact ⟨_,p.next (turned x a b)⟩

theorem last (w : Word) (x : Bool) (a b : Nat)
    (h : Odd w x a b) (l : a+b≤2) : drains w ↔ ¬third x a b := by
  obtain ⟨k,f⟩ := h.step.step.step
  have live (p : Present w k false [false]) : ¬drains w :=
    p.loop (by decide) (Flow.low false)
  rcases a with _|_|_|a <;> rcases b with _|_|_|b <;> try omega
  all_goals cases x
  all_goals first
    | exact ⟨fun z => False.elim (live f z),fun h => False.elim (h (by unfold third;decide))⟩
    | exact ⟨fun _ => by unfold third;decide,fun _ => Present.stop f⟩

theorem thirds (w : Word) (x : Bool) (a b : Nat) (h : Odd w x a b) :
    drains w ↔ ¬third x a b := by
  by_cases l : a+b≤2
  · exact last _ _ _ _ h l
  rw [←preserved]
  exact thirds _ _ _ _ h.step
termination_by a+b
decreasing_by exact contract _ _ _ (by omega)

end Rule30.Penta.Slant.Lever

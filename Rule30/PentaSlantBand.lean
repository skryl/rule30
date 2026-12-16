import Rule30.PentaSlantFold

/-! The two comparisons survive every halving. Each phase assigns
its boundary points to the opposite side. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def band (x : Bool) (a b : Nat) : Prop :=
  if x then b<a ∧ a≤2*b else b≤a ∧ a<2*b

theorem invariant (x : Bool) (a b : Nat) :
    band (first x a b) (left x a) (right x a b) ↔ band x a b := by
  by_cases h : a%2=1 <;> by_cases g : (a+b)%2=1 <;> cases x <;>
    simp [band,first,left,right,kept,opposite,phase,h,g] <;> omega

theorem contract (x : Bool) (a b : Nat) (h : 2<a+b) :
    left x a + right x a b < a+b := by
  unfold left right kept
  cases x <;> cases opposite _ a <;> simp <;> omega

def Returns (w : Word) := ∃ k, phase k=false ∧ tape w k=[true,false,true,false]

theorem recurrent (w : Word) (k : Nat) (p : phase k=false)
    (h : tape w k=[true,false,true,false]) :
    phase (k+2)=false ∧ tape w (k+2)=[true,false,true,false] := by
  have e := block w k [true,false] [true,false] h
  change tape w (k+2)=[true,false]++produced (highs k [true,false]) at e
  rw [highs,p] at e
  rw [show k+2=k+1+1 by rfl,later,later,p]
  exact ⟨rfl,e⟩

theorem forever {w : Word} (a : Returns w) : ¬drains w := by
  obtain ⟨k,p,h⟩ := a
  have l (i : Nat) : phase (k+2*i)=false ∧ tape w (k+2*i)=[true,false,true,false] := by
    induction i with
    | zero => exact ⟨p,h⟩
    | succ i ih => rw [show k+2*(i+1)=k+2*i+2 by omega];exact recurrent _ _ ih.1 ih.2
  rintro ⟨i,e⟩
  have live : tape w (k+2*(i+1))≠[] := by rw [(l _).2];simp
  exact Veil.earlier_live _ _ _ live i (by omega) e

def Verdict (w : Word) (p : Prop) := (p → Returns w) ∧ (¬p → drains w)

def Seen (w : Word) (x : Bool) (a b : Nat) :=
  ∃ k, Present w k (phase (a+b)) (runs x a b)

theorem Seen.step {w : Word} {x : Bool} {a b : Nat} (h : Seen w x a b) :
    Seen w (first x a b) (left x a) (right x a b) := by
  obtain ⟨k,p⟩ := h
  exact ⟨_,p.next (move x a b)⟩

theorem Seen.stops {w : Word} {x : Bool} (h : Seen w x 0 0) : drains w := by
  obtain ⟨k,p⟩ := h
  exact p.stop

theorem Seen.returns {w : Word} (h : Seen w false 1 1) : Returns w := by
  obtain ⟨k,p⟩ := h
  refine ⟨_,p.1,?_⟩
  rw [sweep,p.2]
  rfl

theorem small (w : Word) (x : Bool) (a b : Nat)
    (h : Seen w x a b) (l : a+b≤2) : Verdict w (band x a b) := by
  have f := h.step.step.step
  rcases a with _|_|_|a <;> rcases b with _|_|_|b <;> try omega
  all_goals cases x
  all_goals first
    | exact ⟨fun _ => Seen.returns f,fun e => False.elim (e (by unfold band;decide))⟩
    | exact ⟨fun e => False.elim ((by unfold band;decide : ¬band _ _ _) e),fun _ => Seen.stops f⟩

theorem solve (w : Word) (x : Bool) (a b : Nat) (h : Seen w x a b) :
    Verdict w (band x a b) := by
  by_cases l : a+b≤2
  · exact small _ _ _ _ h l
  rw [←invariant]
  exact solve _ _ _ _ h.step
termination_by a+b
decreasing_by exact contract _ _ _ (by omega)

theorem criterion {w : Word} {x : Bool} {a b : Nat} (h : Seen w x a b) :
    drains w ↔ ¬band x a b := by
  have e := solve _ _ _ _ h
  exact ⟨fun d p => forever (e.1 p) d,e.2⟩

end Rule30.Penta.Slant

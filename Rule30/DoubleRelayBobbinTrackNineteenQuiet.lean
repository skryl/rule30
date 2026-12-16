import Rule30.DoubleRelayBobbinTrackNineteen

/-! Once the population consists only of X(1), every even command is low, including at arbitrarily late requests. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nineteen
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false
variable {x y : Bool} {s : State} {w : Word} {t j n : Nat}

def pairs : Word → Bool
  | [] => true
  | false::_::w => pairs w
  | _ => false

private theorem concat {u : Word} (h : pairs u=true) (g : pairs w=true) :
    pairs (u++w)=true := by
  induction u using pairs.induct with
  | case1 => exact g
  | case2 b t ih =>
    rw [pairs] at h
    rw [List.cons_append,List.cons_append,pairs]
    exact ih h
  | _ => simp [pairs] at h

private theorem valid (n : Nat) : pairs (Weave.input (full n))=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [full,List.replicate_succ,Weave.input,List.flatMap_cons]
    exact concat (by decide) ih

private theorem outputs (i : Fin 8) (a : i.val%2=1) :
    pairs ((Shape.table P).rules i)=true := by
  have h : ∀i : Fin 8,i.val%2=1 → pairs ((Shape.table P).rules i)=true := by decide +kernel
  exact h i a

def Ordered (z : CTS.Config (Shape.table P)) := z.phase.val%2=0 ∧ pairs z.tape=true

private theorem next (z : CTS.Config (Shape.table P)) (h : Ordered z) :
    Ordered (CTS.next (CTS.next z)) := by
  obtain ⟨i,u⟩ := z
  change i.val%2=0 ∧ pairs u=true at h
  cases u with
  | nil => exact h
  | cons b u =>
    cases b with
    | true => simp [pairs] at h
    | false =>
      cases u with
      | nil => simp [pairs] at h
      | cons b w =>
        rw [pairs] at h
        let j : Fin 8 := ⟨(i.val+1)%8,by omega⟩
        have g := outputs j (by change (i.val+1)%8%2=1;omega)
        refine ⟨?_,?_⟩
        · change ((i.val+1)%8+1)%8%2=0
          omega
        cases b
        · exact h.2
        change pairs (w++(Shape.table P).rules j)=true
        exact concat h.2 g

theorem silence (z : CTS.Config (Shape.table P)) (h : Ordered z) (t : Nat) :
    ¬High z (2*t) := by
  induction t generalizing z with
  | zero =>
    obtain ⟨i,u⟩ := z
    change i.val%2=0 ∧ pairs u=true at h
    change u.head?≠some true
    cases u with
    | nil => decide
    | cons b w =>
      cases b
      · simp
      simp [pairs] at h
  | succ t ih =>
    rw [show 2*(t+1)=2+2*t by omega,High,Code.plus]
    exact ih _ (next z h)

theorem forever (n t : Nat) : ¬High (boundary P (full n)) (2*t) :=
  silence _ ⟨rfl,valid n⟩ t

end Rule30.DoubleRelay.Bobbin.Track.Nineteen

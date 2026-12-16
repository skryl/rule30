import Rule30.DoubleRelayBobbinTrackNine

/-! The all-one branch gives no even-time highs ever. In a mixed generation only the first record can contribute an even-time high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

def pairs : Word → Bool
  | [] => true
  | false::_::w => pairs w
  | _ => false

theorem concat {u : Word} (h : pairs u=true) (g : pairs w=true) :
    pairs (u++w)=true := by
  induction u using pairs.induct with
  | case1 => exact g
  | case2 b t ih =>
    rw [pairs] at h
    rw [List.cons_append,List.cons_append,pairs]
    exact ih h
  | _ => simp [pairs] at h

theorem valid (n : Nat) : pairs (Weave.input (full n))=true := by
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

theorem low (h : pairs w=true) (e : j%2=0) : w[j]?≠some true := by
  induction w using pairs.induct generalizing j with
  | case1 => simp
  | case2 b u ih =>
    rw [pairs] at h
    match j with
    | 0 => simp
    | 1 => omega
    | j+2 =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ]
      exact ih h (by omega)
  | _ => simp [pairs] at h

def ys (p : Bool) (u : Word) := Weave.middle (Weave.stream (machine P).compile (p,u))
def record (p b : Bool) := Weave.middle ((machine P).route p b)

theorem append (p : Bool) (u w : Word) : ys p (u++w)=ys p u++ys p w := by
  change Weave.middle ((u++w).flatMap ((machine P).route p))=_
  rw [List.flatMap_append,Weave.middle,List.flatMap_append]
  rfl

theorem one (p b : Bool) (u : Word) : ys p (b::u)=record p b++ys p u :=
  append p [b] u |>.trans (by
    change Weave.middle (((machine P).route p b) ++ []) ++ _=_
    rw [List.append_nil];rfl)

theorem even (p : Bool) (n : Nat) : pairs (ys p (full n))=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show full (n+1)=true::full n by simp [full,List.replicate_succ],one]
    exact concat (by cases p <;> decide) ih

theorem after {z : CTS.Config (Shape.table P)} (e : z.tape=u++w)
    (h : pairs w=true) (g : u.length≤j) (t : j<z.tape.length)
    (v : (j-u.length)%2=0) : ¬High z j := by
  rw [High,(Timing.cut _ _ t).2,e,List.getElem?_append_right g]
  exact low h v

end Rule30.DoubleRelay.Bobbin.Track.Nine

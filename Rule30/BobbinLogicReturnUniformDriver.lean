import Rule30.BobbinLogicReturnUniformPilot

/-!
An affine relabelling of the two pairs of phase values selects
appendants 1 and 4 for a high and appendants 0 and 2 for a low.
The third queue bit is then the response in either case.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act rep shift history)
open Branch (Same)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Head (q : Digit) (b : Bool) := ∀ t : Word, (birth q ++ t)[2]? = some b

def lead (m : Tape) (x : State) (j : Nat) := (turns x j).write + offset m x j

theorem translated (y d : Digit) (h : 2*(y-1)+d ≠ 4) :
    Head (y+3*d) (decode (2*(y-1)+d)) := by
  have e : 2 < (birth (y+3*d)).length ∧
      (birth (y+3*d))[2]? = some (decode (2*(y-1)+d)) := by decide +revert
  intro t
  rw [List.getElem?_append_left e.1,e.2]

variable {n : Nat} {v : Tape} {x y : State}

theorem offset_eq (m : Tape) (e : x.write=y.write) (g : address x n = address y n) :
    offset m x (n+1) = offset m y (n+1) := by
  have a := (agree.of_address e g).trace
  rw [offset,offset,a]

theorem lead_eq (m : Tape) (e : agree x y n) (j : Nat) (l : j≤n) :
    lead m x j = lead m y j := by
  have a : history x j = history y j := by
    cases j with
    | zero => rfl
    | succ j =>
      have z : agree x y j := fun i d => e i (by omega)
      exact z.trace
  rw [lead,lead,offset,offset,e _ l,a]

theorem triple (h : Same n v []) :
    Same n (rep v 3) [] ∧ ∀ s : Tape, s.length=n → shift (rep v 3) s = 3*shift v s := by
  have z (s : Tape) (l : s.length=n) : act v s=s := (h s l).trans (Action.none _)
  refine ⟨?_,fun s l => batch_shift s (z s l) 3⟩
  intro s l
  have g := Affine.multiply (z s l) 3
  rw [g.1,Action.none]

theorem triple.lead (m : Tape) (s : State) (h : Same n v []) :
    Uniform.lead m (extend s (rep v 3)) (n+1) =
      Uniform.lead m s (n+1) + 3*shift v (address s n) := by
  have a := triple h
  have e := extend.agree s a.1
  have z : offset m (extend s (rep v 3)) (n+1) = offset m s (n+1) := by
    rw [offset,offset,e.trace]
  rw [Uniform.lead,Uniform.lead,extend.next _ a.1,z,a.2 (address s n) (Block.history_size ..)]
  exact (show ∀ a b c : Digit, a+b+c = a+c+b by decide) _ _ _

theorem driver (m : Tape) {s : Nat → State} {f : Nat → Bool}
    (p : ∀ a b, (s a).write=(s b).write) (h : Consistent (n+2) s f) :
    ∃ u, (∀ a, agree (extend (s a) u) (s a) (n+2)) ∧
      ∀ a, Head (lead m (extend (s a) u) (n+3)) (f a) := by
  classical
  let pick (t : Tape) := if d : ∃ a, address (s a) (n+2) = t then d.choose else 0
  have spec (a : Nat) : address (s (pick (address (s a) (n+2)))) (n+2) =
      address (s a) (n+2) := by
    have d : ∃ b, address (s b) (n+2)=address (s a) (n+2) := ⟨a,rfl⟩
    dsimp only [pick]
    rw [dif_pos d]
    exact d.choose_spec
  let y (t : Tape) := 2*(lead m (s (pick t)) (n+3) - 1)
  let bit (t : Tape) := f (pick t)
  obtain ⟨v,q,d⟩ := installSafe n y bit
  refine ⟨rep v 3,fun a => extend.agree (s a) (triple q).1,?_⟩
  intro a
  let t := address (s a) (n+2)
  have z := d t (Block.history_size ..)
  have u := h (pick t) a (spec a)
  have e : y t = 2*(lead m (s a) (n+3) - 1) := by
    unfold y lead
    rw [u.1,offset_eq m (p _ _) (spec a)]
  rw [e,show bit t=f a from u.2] at z
  rw [triple.lead m _ q,←z.1]
  exact translated _ _ z.2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform

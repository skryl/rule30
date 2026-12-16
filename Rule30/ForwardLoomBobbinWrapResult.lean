import Rule30.ForwardLoomBobbinWrapFlow
import Rule30.ForwardLoomBobbinSealResult

/-! Two obstructions to regenerating a short controller. Autonomous
prefix extension must be an exact repeat from the start. A Spool
reserve that regenerates between two fringes cannot supply even
five prescribed phases if the left fringe keeps its cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Action (act below)
open Clone (Closes gen orbit)
set_option Elab.async false

variable {s x w y : Tape} {p : Digit}

/-- Classify a whole occurrence inside its descendants. Neither
fringe has any length or internal activity restriction. -/
theorem identity (l : s.length≤4) (e : below w s=x++w++y)
    (a : act w s=four) (d : (send 4 y).write=4) : Only s x w y := by
  exact (law l e).2.resolve_left (fun h=>h 0 a d)

/-- In particular, a right fringe that keeps phase four cannot
accompany a regenerated inverse to the Spool core. -/
theorem right (e : below w Spool.pulse=x++w++y)
    (a : act w Spool.pulse=Spool.high) (d : (send 4 y).write=4) : False := by
  have h := identity (by decide) e a d
  exact (show Spool.pulse≠four by decide) h.1

theorem write_append (p : Digit) (u v : Tape) :
    (send p (u++v)).write=(send (send p u).write v).write := by
  rw [send.append];rfl

/-- If the left fringe preserves phase four for just one sweep,
the right fringe is arbitrary. The fifth sweep cannot close. -/
theorem spool (e : below w Spool.pulse=x++w++y) (d : (send 4 x).write=4) :
    act w (Spool.pulse++[4])≠Spool.high++[4] := by
  intro h
  rw [Action.extend] at h
  obtain ⟨a,b⟩ := List.append_inj h (by rw [Action.length];rfl)
  have f : (send 4 w).write=4 := (List.cons.inj a).1
  rw [e,act,write_append,write_append,d,f] at b
  exact right e a (List.cons.inj b).1

/-- A genuine regenerative bridge would have to close at the next
entrance of the core. A left fringe of Fibonacci letters suffices
for this obstruction, with no assumption on the right fringe. -/
theorem reserve (e : below w Spool.pulse=x++w++y) (h : Spool.safe true x) :
    act w (Spool.train 2)≠Spool.link 2 := by
  intro a
  have d : (send 4 x).write=4 := (List.cons.inj (Spool.expanded h).1).1
  have f : Spool.train 2=(Spool.pulse++[4])++[3,4,3] := rfl
  have g : Spool.link 2=(Spool.high++[4])++[4,4,4] := rfl
  rw [f,g,Action.extend] at a
  exact spool e d (List.append_inj_left a (by rw [Action.length];rfl))

/-- The moment a prefix begins to grow, the current short history
must fail to repeat forever. -/
theorem immediate (l : s.length≤4) (e : below w s=w++y)
    (h : ∀n≤58, Closes p s w n) : y=[] := by
  let v := (act w s,y)
  have b : Safe v := (law (x:=[]) l e).1
  have phase (n : Nat) (t : n≤58) : p::(gen v n).1=s++[p] := by
    rw [←(Clone.increments e n).1]
    exact h n t
  have c : (gen v 58).2=[] := by
    have z := (Seal.stop l e (h 58 (Nat.le_refl _))).symm.trans (Clone.increments e 58).2
    exact (List.append_cancel_left ((List.append_nil _).trans z)).symm
  suffices ∀n≤58, (gen v n).2=[] → y=[] from this _ (Nat.le_refl _) c
  intro n
  induction n with
  | zero => exact fun _ f=>f
  | succ n ih =>
    intro t f
    apply ih (by omega)
    obtain ⟨j,a⟩ := Seal.gen_run v n
    have g := b j
    rw [←a,fresh,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at g
    apply g.resolve_right
    intro k
    have z := (List.cons.inj ((phase _ t).trans (phase n (by omega)).symm)).2
    apply k
    rw [show Clone.advance (gen v n)=gen v (n+1) by rw [gen.add];rfl]
    exact Prod.ext z f

theorem oneCheck (l : s.length≤4) (e : below w s=w++y) :
    (∀n, Closes p s w n) ↔ Closes p s w 0 ∧ below w s=w := by
  constructor
  · intro h
    exact ⟨h 0,by rw [e,immediate l e (fun n _=>h n),List.append_nil]⟩
  rintro ⟨b,g⟩ n
  have f : orbit s w n=w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [orbit,ih,g]
  unfold Closes
  rw [f]
  exact b

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap

import Rule30.DoubleTapePentRadixClockEdit

/-!
A period comparison may start before a slot change and end after it.
A single condition covers those straddling tests as well.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
open Beat (trace)
set_option Elab.async false

variable {p : Cycle} {s r : State} {i t : Nat} {right : Bool} {q : Block}

theorem Target.baseline (h : Target p s i right) (u : t%6566≠1253) :
    column p s i right t=trace (board p s) t := by
  by_cases e : date i<t
  · rw [h.splice e]
    have aux (a : State) := PeriodTest.compare (regular p) (repeats p) s a
      (Nat.zero_le (t/6566)) (Nat.mod_lt t (by decide : 0<6566)) u
    have w := (aux (alternate p i)).symm.trans (aux s)
    rw [Nat.div_add_mod] at w
    exact w
  unfold column
  split
  · rfl
  rw [show t=date i by omega,Nat.sub_self,trace,run]
  exact Classical.byContradiction fun a =>
    (show (-535:Int)≠position right by cases right <;> decide)
      ((edit_site p s i right _).mp a)

theorem Target.bit (h : Target p s i right) (j : Nat) :
    column p s i right (6566*j+1253)=decide (events p s i j=0) := by
  have a := h.view j 1253 (by decide) (by decide)
  rwa [PeriodTest.exceptional (by decide),if_pos rfl] at a

theorem Target.change_iff (h : Target p s i right) (t : Nat) :
    changed p (column p s i right) t ↔
      t%6566=1253 ∧ ¬(events p s i (t/6566+p.size)=0 ↔ events p s i (t/6566)=0) := by
  by_cases d : t%6566=1253
  · have v : 6566*(t/6566)+1253=t := by omega
    have a := h.bit (t/6566)
    have b := h.bit (t/6566+p.size)
    rw [v] at a
    rw [show 6566*(t/6566+p.size)+1253=6566*p.size+t by omega] at b
    rw [changed,b,a,ne_eq,decide_eq_decide]
    exact (and_iff_right d).symm
  rw [changed,h.baseline d,h.baseline (by omega : (6566*p.size+t)%6566≠1253)]
  have g := PeriodTest.all_ticks (regular p) (repeats p) s t
  exact iff_of_false (fun a => d (g.mp a).1) (fun a => d a.1)

theorem Target.change_live (h : Target p q.phase i right)
    (a : ¬Halts CTS.next CTS.halted (CTS.initial p.program q.bits)) (t : Nat) :
    changed p (column p q.phase i right) t ↔
      t%6566=1253 ∧
        (i≤t/6566 ∨ (i≤t/6566+p.size ∧ turn p i≠turn p (t/6566+1))) := by
  have e (j : Nat) : events p q.phase i j=0 ↔ i≤j ∧ turn p i=turn p (j+1) := by
    rw [events]
    by_cases l : j<i
    · have d : sample p q.phase j≠0 := quiet (fun f => a ⟨j+1,f⟩)
      simp [l,d,Nat.not_le.mpr l]
    have w : sample p (alternate p i) j=marker (turn p i ^^ turn p (j+1)) := alternate_run p i _
    rw [if_neg l,w,marker_zero]
    simp only [Nat.le_of_not_gt l,true_and]
    cases turn p i <;> cases turn p (j+1) <;> simp
  rw [h.change_iff,e,e,show t/6566+p.size+1=t/6566+1+p.size by omega,switched]
  cases turn p i <;> cases turn p (t/6566+1) <;> simp <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock

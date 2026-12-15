import Rule30.HiddenTileLarchAlarm

/-! Just the first two rays below the sender suffice for an
observable change at the gate. This version makes the waiting
and triggering mechanism testable in a small direct replay. -/
namespace Rule30.HiddenTile.Larch
open Fir (view)
open Ruler (frame)
open Oak (Strike)

def pulse (r : Nat → Row) (w i : Nat) :=
  r (date w i+1) (↑(date w i)-1)
def Pulses (r : Nat → Row) (w k : Nat) (b : Bool) :=
  (∀t,alarm r t ↔ t=contact w k b ∧ b=true) ∧
  (∀i,i≤epoch k b → pulse r w i=(!(b && decide (i=epoch k b))))

variable {w k d j i : Nat} {b : Bool} {r : Nat → Row} {x : Row}

theorem gateLow : Yew.closed desk (-2)=false := by
  rw [Yew.closed, if_pos (by decide),desk,Yew.panel,Difference.Pivot.Port.paint,
    if_neg (by decide)]
  decide

theorem signal (l : 2≤w) (p : Prelude r) (a : Follow r x)
    (g : Ready x w) (h : Approach x b (trial w (epoch k b))) : Pulses r w k b := by
  constructor
  · intro t
    have c : arrival r t ↔ t=contact w k b := by
      by_cases q : t<12965
      · exact iff_of_false (fun e => e.1 (p t q)) (by unfold contact date;omega)
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
      rw [endOf p a,h.first,contact,date];omega
    have e := congrFun (a (trial w (epoch k b))) 0
    rw [view,Int.add_zero,h.2.2] at e
    change r (contact w k b) (contact w k b)=(!b) at e
    rw [alarm,c]
    by_cases u : t=contact w k b
    · rw [u,e];simp
    simp [u]
  intro i q
  have u : pulse r w i=frame x (trial w i+1) (-2) := by
    rw [←a,view,pulse,date];congr 1 <;> omega
  have f : frame x (trial w i) (-2)=false := by
    have m : trial w i≤trial w (epoch k b) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ q) _
    rw [h.below m _ (by decide),g.cycle l i _ (by omega),gateLow]
  rw [u,Ruler.add,Rotor.tick,f,show (-2:Int)+1= -1 by decide,
    show (-2:Int)+2=0 by decide,Bool.false_xor]
  rcases Nat.lt_or_eq_of_le q with v|rfl
  · have m : trial w i<trial w (epoch k b) := by
      unfold trial
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left v
        (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) _
    rw [h.1 _ m _ (by omega) (by omega),phase.trial,Bool.true_or,
      decide_eq_false (by omega : i≠epoch k b),Bool.and_false,Bool.not_false]
  rw [decide_eq_true rfl,Bool.and_true,h.2.1,h.2.2,Bool.false_or]

theorem send (l : 2≤w) (k : Nat) (b : Bool) :
    let x := board w k b
    Test (transmitter x w k) b ∧ Pulses (run x) w k b := by
  have g := (installed w k b).send
  have h := g.1.cross (by omega)
  rw [home] at h
  have u := fixed l k b
  exact ⟨⟨g.2,(Cedar.transcript g.2 0).2.2.2.2.2⟩,
    signal l u.prelude (follow _) u.after h⟩

theorem canceled (l : 2≤w) (k : Nat) (a : Strike d j) :
    Pulses (edit w k d j) w k false := by
  have z := (installed w k true).veto a
  have y := z.ready
  have v := z.cross (by omega)
  rw [edit.start] at y v
  exact signal l (edit.before l k d j) (edit.tail _ _ a) y v

end Rule30.HiddenTile.Larch

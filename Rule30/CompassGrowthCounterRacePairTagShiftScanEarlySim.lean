import Rule30.CompassGrowthCounterRacePairTagShiftScanEarly

/-!
At an ordinary command the nonempty head is still exactly
the complement of site 8. Halt is registered on the immediately
following row, even when the next opening would be ten ticks away.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
namespace Early

structure Track (c : Config) (z : Row) (d : Nat → Nat) : Prop where
  start : d 0=0
  stop : ∀i,CTS.halted (after c i) ↔ alarm.fires (run z (d i))
  head : ∀i,¬CTS.halted (after c i) →
    (after c i).tape.head?=some (read (run z (d i)))
  grows : ∀i,¬CTS.halted (after c i) → d i<d (i+1)
  quiet : ∀i,∀u<d i,¬alarm.fires (run z u)

inductive Here : Config → Row → Prop
  | frame (c : Config) (z : Row) (d : Nat → Nat) (i : Nat) (h : Track c z d) :
      Here (after c i) (run z (d i))

variable {c : Config} {z : Row} {d : Nat → Nat} {i k n : Nat}

theorem Here.check (h : Here c z) :
    (CTS.halted c ↔ alarm.fires z) ∧ (¬CTS.halted c → c.tape.head?=some (read z)) := by
  cases h with
  | frame _ _ _ i a => exact ⟨a.stop i,a.head i⟩

def monitor : Simulation (@CTS.next program) CTS.halted alarm where
  Rel := Here
  finish := by
    intro c z h f
    exact ⟨0,h.check.1.mp f⟩
  advance := by
    rintro _ _ ⟨c,z,d,i,h⟩ l
    have a := h.grows i l
    refine ⟨d (i+1)-d i,by omega,?_,?_⟩
    · rw [←next,←run_add,Nat.add_sub_of_le (Nat.le_of_lt a)]
      exact .frame _ _ _ _ h
    intro j b
    rw [←run_add]
    exact h.quiet (i+1) _ (by omega)

theorem Track.init (h : Track c z d) : monitor.Rel c z := by
  have a := Here.frame c z d 0 h
  rw [h.start,run] at a
  exact a

def clipped (n i : Nat) := min (elapsed i) (report n)

theorem before_report (l : i<8*block n) :
    clipped n i=elapsed i ∧ elapsed i<report n := by
  have e : elapsed i<report n := by unfold report elapsed;omega
  exact ⟨Nat.min_eq_left (Nat.le_of_lt e),e⟩

theorem exhausted (l : 8*block n≤i) :
    clipped n i=report n ∧ CTS.halted (source (finite n) i) := by
  refine ⟨Nat.min_eq_right (by unfold report elapsed;omega),?_⟩
  induction l with
  | refl => rw [terminal];rfl
  | step _ ih =>
    change CTS.halted (after _ (_+1))
    rw [next,CTS.next]
    split
    · exact ih
    rename_i _ _ e
    change (source (finite n) _).tape=_ at e
    rw [show (source (finite n) _).tape=[] from ih] at e
    contradiction

theorem terminating (n : Nat) :
    Track (CTS.initial program (finite n)) (board.row (finite n)) (clipped n) := by
  have h := unmarked n
  refine ⟨by simp [clipped,elapsed],?_,?_,?_,?_⟩
  · intro i
    by_cases l : i<8*block n
    · rw [(before_report l).1]
      exact iff_of_false (finite_live l) (h.2 _ (before_report l).2)
    obtain ⟨e,v⟩ := exhausted (by omega : 8*block n≤i)
    rw [e]
    exact iff_of_true v h.1
  · intro i b
    have l : i<8*block n := Nat.lt_of_not_ge (fun a => b (exhausted a).2)
    rw [(before_report l).1]
    exact (finite_command (Nat.le_of_lt l)).check.1 b
  · intro i b
    have l : i<8*block n := Nat.lt_of_not_ge (fun a => b (exhausted a).2)
    unfold clipped report elapsed;omega
  intro i u l
  exact h.2 u (by unfold clipped at l;omega)

theorem continuing (h : k≤n) :
    Track (CTS.initial program (extra n k)) (board.row (extra n k)) elapsed := by
  refine ⟨rfl,fun i => iff_of_false (extra_live _ _ i) (marked h _),
    fun i b => (extra_command h i).check.1 b,?_,fun _ _ _ => marked h _⟩
  intro i _
  unfold elapsed;omega

theorem realization (h : k≤n) :
    monitor.Rel (CTS.initial program (finite n)) (board.row (finite n)) ∧
    monitor.Rel (CTS.initial program (extra n k)) (board.row (extra n k)) ∧
    First (run (board.row (finite n))) (elapsed (8*block n-1)+1) ∧
    (∀t,¬alarm.fires (run (board.row (extra n k)) t)) ∧
    (∀t≤report n,pulse (run (board.row (finite n)) t)=order t) ∧
    (∀t,pulse (run (board.row (extra n k)) t)=order t) := by
  rw [show elapsed (8*block n-1)+1=report n by unfold elapsed report block;omega]
  exact ⟨(terminating n).init,(continuing h).init,unmarked n,marked h,
    fun _ e => (Shift.unshifted n).2.2.1 _ (by unfold report at e;unfold close;omega),
    (shifted_run h).2.2.1⟩

end Early

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

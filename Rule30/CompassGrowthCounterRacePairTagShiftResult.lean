import Rule30.CompassGrowthCounterRacePairTagShiftBoard

/-!
The first instruction opens on tick zero. Read only sites
3 through 11 on every row. The five-site clock identifies
every instruction, including the first empty one. The single
head cell and six-site empty word have fixed locations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def elapsed (i : Nat) := 11*(i/2)+i%2
def close (n : Nat) := 44*block n
def order (t : Nat) := if t%11=0 then 1 else if t%11=1 then 2 else 0
def opening (k : Nat) := 22*block k+2

structure Command (w : Tape) (i : Nat) : Prop where
  gate : pulse (run (board.row w) (elapsed i))=(if i%2=0 then 1 else 2)
  state : At (source w i) (run (board.row w) (elapsed i))
  clock : (source w i).phase=phase i
  silent : Quiet (board.row w) (elapsed i)

variable {n k j i t : Nat} {w : Tape} {z : Row}

theorem Command.check (a : Command w i) :
    let r := run (board.row w) (elapsed i)
    (¬CTS.halted (source w i) → (source w i).tape.head?=some (!r 8)) ∧
    (CTS.halted (source w i) ↔ detector.fires r) := a.state.now

theorem time (i : Nat) : 97+elapsed i=date i := by
  unfold date elapsed slot;omega

theorem beats (t : Nat) : rhythm (97+t)=order t := by
  unfold rhythm order
  repeat' split
  all_goals omega

theorem aligned_clock (i : Nat) : order (elapsed i)=if i%2=0 then 1 else 2 := by
  unfold order elapsed
  repeat' split
  all_goals omega

private theorem visible (b : board.row w=run z 97) (h : scheduled w z)
    (a : alive w i) (f : pulse (run z (date i))=rhythm (date i)) : Command w i := by
  have e := h i a
  constructor
  · rw [b,←run_add,time,f,←time,beats,aligned_clock]
  · rw [b,←run_add,time];exact .command w z i h a
  · exact e.clock
  intro j l
  rw [b,←run_add]
  exact e.dark _ (by rw [←time];omega)

theorem finite_command (l : i≤8*block n) : Command (finite n) i :=
  visible (prepared_dry n) (first n) (fun _ b => finite_live (by omega))
    (dry_pulse (by unfold date slot;omega))

theorem extra_command (h : k≤n) (i : Nat) : Command (extra n k) i :=
  visible (prepared_wet h) (second h) (fun _ _ => extra_live _ _ _) (wet_pulse h _)

theorem boot (c : Command w 0) : sim.Rel (CTS.initial program w) (board.row w) :=
  ⟨0,by decide,c.state,fun _ l => False.elim (by omega)⟩

theorem unshifted (n : Nat) :
    let r := run (board.row (finite n))
    sim.Rel (CTS.initial program (finite n)) (board.row (finite n)) ∧
    firstHit r (close n) ∧ (∀t≤close n,pulse (r t)=order t) ∧
    alive (finite n) (8*block n) ∧ CTS.halted (source (finite n) (8*block n)) := by
  have c := finite_command (Nat.le_refl (8*block n))
  have h := finite_result n
  refine ⟨boot (finite_command (by omega)),?_,?_,h.2.2.1,h.2.2.2.1⟩
  · rw [show close n=elapsed (8*block n) by unfold close elapsed;omega]
    exact ⟨c.check.2.mp h.2.2.2.1,c.silent⟩
  intro t l
  rw [prepared_dry,←run_add,dry_pulse (by unfold slot;unfold close at l;omega),beats]

theorem shifted_run (h : k≤n) :
    let r := run (board.row (extra n k))
    sim.Rel (CTS.initial program (extra n k)) (board.row (extra n k)) ∧
    (∀t,¬detector.fires (r t)) ∧ (∀t,pulse (r t)=order t) ∧
    ∀i,¬CTS.halted (source (extra n k) i) := by
  refine ⟨boot (extra_command h 0),?_,?_,extra_live _ _⟩
  · intro t;rw [prepared_wet h,←run_add];exact wet_never h _
  intro t;rw [prepared_wet h,←run_add,wet_pulse h,beats]

theorem result (h : k≤n) :
    (Halts CTS.next CTS.halted (CTS.initial program (finite n)) ↔
      detector.eventually (board.row (finite n))) ∧
    (Halts CTS.next CTS.halted (CTS.initial program (extra n k)) ↔
      detector.eventually (board.row (extra n k))) :=
  ⟨sim.correct (unshifted n).1,sim.correct (shifted_run h).1⟩

theorem controlled (h : k≤n) :
    let t := opening k
    let a := run (board.row (finite n)) t
    let v := run (board.row (extra n k)) t
    a 11=false ∧ v 11=true ∧ (∀i,i≠11 → a i=v i) ∧
    Growth.replace a 11 true=v ∧ Growth.replace v 11 false=a ∧
    (∀u,¬detector.fires (add n (block k) (97+u))) ∧
    firstHit (fun u => remove n k (97+u)) (close n) ∧
    (∀u,pulse (add n (block k) (97+u))=order u) ∧
    (∀u≤close n,pulse (remove n k (97+u))=order u) := by
  have e := reversed h
  dsimp only
  rw [prepared_dry,prepared_wet h,←run_add,←run_add,
    show 97+opening k=issue (2*block k) by unfold issue slot opening;omega]
  obtain ⟨u,v,a,b,c⟩ := handoff h
  refine ⟨u,v,a,b,c,fun _ => e.1 _,?_,?_,?_⟩
  · constructor
    · dsimp only
      rw [show 97+close n=slot (4*block n) by unfold close slot;omega];exact e.2.1
    intro i l
    exact e.2.2 _ (by unfold close at l;unfold slot;omega)
  · intro i;rw [add_pulse (by unfold block;omega),beats]
  intro i l
  rw [remove_pulse h (by unfold close at l;unfold slot;omega),beats]

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

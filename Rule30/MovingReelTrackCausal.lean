import Rule30.MovingReelTrackReturn

/-!
The two recurrent executions never empty their tapes. A diagnostic
phase edit on the five-bit tape redirects the first two turns.
The stronger one-site result on the three-bit tape holds forever.
-/
namespace Rule30.MovingReel.Track
open Rotor.Front.Pair.Compass.Queue.Flare (same)
open DoubleRelay.Bobbin.Weave (State Stops)

theorem Executes.live {z : Row} {s : State} (h : Executes z s) :
    ¬Stops device.compile s := by
  rw [device.terminal]
  rintro ⟨k,r⟩
  obtain ⟨t,p⟩ := h.forever k
  have a : (read (run z t)).2=[] :=
    (congrArg (fun x => x.2.2) (p.exact h).2.2).trans r
  simp [read,length] at a
  split at a <;> split at a <;> simp at a

theorem idle5 (k : Nat) : run (start false) (11*k)=start false := by
  funext j
  rw [start,←run_add,show reference false=Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.wall from rfl,
    empty,empty]
  apply same
  omega

private theorem move {z : Row} {d : Nat} (a : 0<d) (b : d≤7)
    (e : view (run z d)=(true,device.turn (read z)))
    (f : ∀i : Fin d,0<i.val → strobe (run z i.val)=false) : Next z d :=
  ⟨a,b,e,fun i g u => f ⟨i,u⟩ g⟩

set_option maxHeartbeats 800000 in
theorem fiveSite (k : Nat) :
    let z := run (start false) (11*k)
    let y := Spark.altered z
    view z=(true,initial false) ∧ view y=(true,initial true) ∧
    Next z 7 ∧ Next y 2 ∧ Next (run y 2) 3 := by
  dsimp only
  rw [idle5]
  refine ⟨outset false,by decide +kernel,?_,?_,?_⟩
  · apply move (by decide) (by decide)
    · rw [snapshot];decide +kernel
    intro i a
    exact (congrArg Prod.fst (snapshot false i.val)).trans
      ((by decide +kernel : ∀j : Fin 7,0<j.val →
        (ports false (j.val%11)).1=false) i a)
  · apply move <;> decide +kernel
  apply move <;> decide +kernel

end Rule30.MovingReel.Track

import Rule30.TwoSixValvePipeBoot

/-!
Halt is read from one delayed physical channel at the output port.
The trigger and selector use the travelling pulse and physical
samples. The unbounded line and ray addressing remain external.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board)
open Ray (Table)

variable {m : Nat}

def alarm (s : Board) (u : Unit m) :=
  raw s u.port (Log.address (Ray.ROM.length m) (u.first-(m+2)))

variable (p : Table m) (c : Ray.State m)

theorem position (n : Nat) :
    Log.address (Ray.ROM.length m) ((unit p c (n+1)).first-(m+2))=Grid.index c n := by
  have l := (Grid.ready p c n).fit
  obtain ⟨w,_,g⟩ := l.active.ready.data.old
  have y : (Grid.state p c n).layout.width≤(Grid.state p c n).layout.count := by
    rw [l.width,l.count,g.limit]
    simp only [Log.raw,List.length_append];omega
  rw [progress,Grid.index,Grid.alarm,←(Grid.layout p c n).1]
  simp only [unit]
  congr 1
  omega

theorem report (n : Nat) :
    alarm (source p c) (unit p c (n+1))=Grid.sample p c n (Grid.date p c (n+1)) := by
  rw [alarm,position,Grid.raw]
  exact raw_eq (Valve.calibrated _) _ _ _

theorem output (n : Nat) {u : Unit m} (h : Reach p c (source p c) (Log.input p c) (n+1) u) :
    alarm (source p c) u=true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  rw [(actual p c _ _).mp h,report,Grid.report]

theorem equivalent :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n u, Reach p c (source p c) (Log.input p c) (n+1) u ∧ alarm (source p c) u=true := by
  rw [Grid.equivalent]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,_,reachable p c _,by rw [report];exact h⟩
  rintro ⟨n,u,h,g⟩
  exact ⟨n,(Grid.report p c n).mpr ((output p c n h).mp g)⟩

end Rule30.Two.Six.Valve.Pipe

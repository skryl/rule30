import Rule30.WatchHeadForkParallel

/-! Arbitrary Boolean instructions can be chained through these
counters. For every positive radius all final Boolean outputs inside
the stages are low. The next live Boolean instruction is selected by
the timing verdict. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

def cascade (m : Nat) (us : Program) := us.map (amplify m)

theorem compiled (m : Nat) (us : Program) (q : Bool) :
    valid q (cascade m us) ∧ output q (cascade m us)=answer q us := by
  induction us generalizing q with
  | nil => exact ⟨trivial,rfl⟩
  | cons u us ih =>
    have f := amplifier m u q
    rw [cascade,List.map_cons,valid,output,f.2.2,answer]
    exact ⟨⟨f.1,(ih _).1⟩,(ih _).2⟩

def program (m : Nat) (w : List Bool) (q : Bool) : Code :=
  ⟨q,cascade m (parity w),[]⟩

theorem transmitted (m : Nat) (us vs : Program) (q : Bool) :
    let c : Code := ⟨q,cascade m us,vs⟩
    Live (frame c.seed (duration c.stages)) (-↑(span c.stages))
      (answer q us) (load vs blank) := by
  have e := (Code.mk q (cascade m us) vs).ready.after (compiled m us q).1
  dsimp only at e ⊢
  rwa [Int.zero_sub,(compiled m us q).2] at e

theorem fixed (m : Nat) (q : Bool) (w : List Bool) :
    let c := program m w q
    Live (frame ((install (fun r => program m r q)).row w) (duration c.stages))
      (-↑(span c.stages)) (answer q (parity w)) blank := by
  rw [realization (fun r => program m r q) w (compiled m (parity w) q).1]
  exact transmitted m (parity w) [] q

end Rule30.HeadFork

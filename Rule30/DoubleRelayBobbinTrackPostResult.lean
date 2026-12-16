import Rule30.DoubleRelayBobbinTrackPostJudge

/-! Finite approximations and a fixed Script instance. The
infinite row has an explicit cellwise definition. Its unbounded
western preparation is still an external operation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open TrackTriplet (init stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem histories (m : Nat) :
    finite (part h m).x ((log h m).landing+17036) ∧
    (∀t≤(log h m).stop,∀j : Int,-884≤j → run (part h m).x t j=run (row h) t j) ∧
    ∀n≤m,(log h n).valid (part h m).clock P w ∧
      (log h n).seen (part h m).x (prior P w (log h n).rank) (stream P w (log h n).rank) := by
  have a := reports h m
  exact ⟨a.1,fun t l j u => (log h m).transfer (fixed h m) t j (by
    unfold Record.west;omega),a.2⟩

theorem sameRanks {Q v : Word} {G : Prop} (g : Latch.Emitter Q v G)
    (e : P.length=Q.length) (f : w.length=v.length) (n : Nat) :
    (log h n).rank=(log g n).rank := by rw [plan,plan,e,f]

theorem raw (n : Nat) :
    let d := log h n
    let x := row h
    run x d.receipt 164=(run x d.date (d.site-2) && run x d.date d.site) := by
  dsimp only
  have a := (all h n).2
  rw [a.2.2.1.1,a.1,a.2.1]

theorem recurrent (g : H) : repeats Fast.marker (row h) := by
  intro cut
  obtain ⟨n,u,f⟩ := (Wheel.detect h (cut+1)).mpr g
  have a := length h (n-1)
  have d := (later h (n-1)).2.1
  rw [Nat.sub_add_cancel (by omega)] at d
  have l := (log h n).before
  exact ⟨(log h n).landing+(36181+68144*n),by omega,f n (Nat.le_refl _)⟩

namespace Script
open Latch.Script (P word correct)
variable {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem selected (cut : Nat) :
    ((∃n≥cut,run (row (correct p s)) (log (correct p s) n).receipt 164=true) ↔
      Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃n≥cut,∀m≤n,Fast.marker (row (correct p s))
        ((log (correct p s) n).landing+(36181+68144*m))) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  ⟨Wheel.single _ _,Wheel.detect _ _⟩

end Script
end Rule30.DoubleRelay.Bobbin.Track.Post.Resume

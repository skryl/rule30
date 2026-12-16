import Rule30.CopperGuardPostResume

/-! A periodic western tail cannot reproduce all terminal strips
of the recurring Post row, even if their data and tag bits are changed. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)


theorem eventually (a p : Nat) (l : 0<p) :
    ∃K,∀n≥K,∀x : Row,Exterior x a p →
      ¬Support x (log h n).date (log h n).hops := by
  obtain ⟨K,f⟩ := limited a p l
  refine ⟨K,?_⟩
  intro n u x e
  have d := far h n
  exact f x e _ _ (by omega)

theorem escaping (a p : Nat) (l : 0<p) :
    ∃K,∀n≥K,¬Exterior (part h n).x a p := by
  obtain ⟨K,f⟩ := eventually h a p l
  exact ⟨K,fun n u e => f n u _ e (finiteSupport h n)⟩

theorem aperiodic (a p : Nat) (l : 0<p) : ¬Exterior (row h) a p := by
  obtain ⟨K,f⟩ := eventually h a p l
  exact fun e => f _ (Nat.le_refl K) _ e (retained h K)

theorem noReturn (u v : Nat) (l : 0<v) : ¬HiddenTile.Birch.Returns (row h) u v := by
  intro r
  obtain ⟨a,p,g,_,q⟩ := r.exterior l
  exact aperiodic h a p g q

end Rule30.Copper.GuardPost

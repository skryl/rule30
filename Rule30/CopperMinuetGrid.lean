import Rule30.CopperMinuetInterval

/-! Every qualifying pair on the fixed Script table lies on the absolute twenty-command grid, including any initial transient. Any unbounded subsequence of whole tests suffices. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (machine Emitter initial seed)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned)
variable {P v : Word} {H : Prop} {j : Nat}

theorem aligned_seed (g : Emitter P v H) (a : Regular P)
    (z : iterateSource CTS.next (initial P v) j=seed P) : j%40=0 := by
  have h := g.explicit.mp ⟨j,Track.Latch.sample _ z⟩
  obtain ⟨m,e⟩ := stable g a h
  have h' := Track.Latch.sample P (e (m+j) (by omega))
  have f := Track.Triple.later z (show j≤40*(m+j) by omega) h'
  rw [Track.Latch.triple_iff] at f
  omega

theorem aligned_half (g : Emitter P v H) (a : Regular P) (z : Half P v j) :
    j%20=0 := by
  obtain ⟨p,q⟩ := z
  cases p
  · have := aligned_seed g a (j:=j) q
    omega
  have d : iterateSource CTS.next (initial P v) (j+20)=seed P := by
    rw [Code.plus,q,Track.Latch.half]
    rfl
  have := aligned_seed g a d
  omega

theorem every_twenty (g : Emitter P v H) (a : Regular P) (t : Tuned P) (h : H) :
    ∃N,∀b j,N≤j → (PulsePair (trace P v b) j ↔ j%20=0) := by
  obtain ⟨m,e⟩ := stable g a h
  refine ⟨40*m,fun b j l => ?_⟩
  rw [interval t g]
  constructor
  · exact aligned_half g a
  intro z
  by_cases u : j%40=0
  · rw [show j=40*(j/40) by omega]
    exact ⟨false,e _ (by omega)⟩
  rw [show j=40*(j/40)+20 by omega]
  exact next_half ⟨false,e _ (by omega)⟩

/-- A receiver may discard whole tests in any pattern. Only retained
tests are required to read both endpoints. -/
def Unbounded (keep : Nat → Bool) := ∀m,∃k,m≤k ∧ keep k=true

theorem gaps (g : Emitter P v H) (a : Regular P) (t : Tuned P)
    (b : Bool) {keep : Nat → Bool} (e : Unbounded keep) (n : Nat) :
    (∃k,n≤k ∧ keep k=true ∧ PulsePair (trace P v b) (20*k)) ↔ H := by
  constructor
  · rintro ⟨k,_,_,z⟩
    exact half_sound g ((interval t g b _).mp z)
  intro y
  obtain ⟨m,w⟩ := every_twenty g a t y
  obtain ⟨k,l,q⟩ := e (m+n)
  exact ⟨k,by omega,q,(w b _ (by omega)).mpr (by omega)⟩

theorem reads (g : Emitter P v H) (a : Regular P) (retry : Nat → Nat)
    {keep : Nat → Bool} (e : Unbounded keep) (n : Nat) :
    (∃k,n≤k ∧ keep k=true ∧ Track.Latch.read P v retry (40*k)=true ∧
       Track.Latch.read P v retry (40*k+20)=true) ↔ H := by
  constructor
  · rintro ⟨k,_,_,z⟩
    exact sound g ((reports g retry k).mp z)
  intro y
  obtain ⟨m,w⟩ := stable g a y
  obtain ⟨k,l,q⟩ := e (m+n)
  exact ⟨k,by omega,q,(reports g retry k).mpr (w k (by omega))⟩

end Rule30.Copper.Minuet

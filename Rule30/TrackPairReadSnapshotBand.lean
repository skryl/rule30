import Rule30.TrackPairReadSnapshotSparse

/-! A smaller contiguous window. From the proposed history take
off the suffix it would append. A suffix mismatch rules out a hit
without looking at the row. The remaining length controls the width. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass hiding ray
open Queue (Panel panel body)
open Pulse (Word)
open TrackFlag.Walk (valid wins index plan date cycle exponent depth ray duration)
set_option Elab.async false
set_option maxHeartbeats 2300000

def narrow (p : CTS.Program) (e : Nat) := (panel p).distance (precision p e)-1
def direct (p : CTS.Program) (e : Nat) := size (panel p) (3*(initial p e).length+1)

variable {p : CTS.Program} {w : Word} {e n : Nat}

theorem narrowBound (p : CTS.Program) (e : Nat) : narrow p e<direct p e := by
  have g := (panel p).geometry (precision p e)
  have u := far (panel p) (3*(initial p e).length+1) 2 (by decide)
  change (panel p).source-↑(direct p e)≤(panel p).tap (precision p e) at u
  unfold narrow
  omega

theorem directBound (a : valid p e) : direct p e≤depth (base p e) := by
  obtain ⟨v,h⟩ := baseValid a
  have g := TrackFlag.Walk.scale v
  rw [h] at g
  have y : (initial p e).length≤(plan p e).length := List.length_take_le' ..
  have u : direct p e≤size (panel p) (3*(plan p e).length+1) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have f : size (panel p) (3*(plan p e).length+1)=2*size (panel p) (3*(plan p e).length) := by
    unfold size
    rw [show 3*(plan p e).length+1+2=3*(plan p e).length+2+1 by omega,Nat.pow_succ]
    ac_rfl
  unfold depth duration
  omega

theorem directSize (p : CTS.Program) (e : Nat) :
    direct p e=16*(panel p).P*height (initial p e).length := by
  unfold direct size height
  rw [show 3*(initial p e).length+1+2=3*(initial p e).length+3 by omega,Nat.pow_add]
  rw [show 16=2*2^3 by decide]
  ac_rfl

def reads (x : Row) (t n : Nat) :=
  (word x (↑t-2-↑n) n).all (fun v => !v)

theorem band (g : valid p e) (l : narrow p e≤n) (u : n≤depth (base p e)) :
    (possible p e ∧ reads (run ((Queue.code p).row w) (date p e)) (date p e) n=true) ↔
      wins p w e := by
  rw [reads,zeros]
  have q := (panel p).geometry (precision p e)
  have v : (panel p).source=(-2:Int) := rfl
  constructor
  · rintro ⟨a,h⟩
    apply (target g a).mp
    apply ((panel p).reset _ _).mp
    apply ((panel p).blank _ _).mpr
    have m := TrackFlag.Walk.marker p w e
    rw [show ray e+2*↑(duration e)=(panel p).source by unfold ray depth;omega,
      TrackFlag.Walk.snapshot] at m
    refine ⟨m,?_⟩
    intro i b k
    rw [←TrackFlag.Walk.snapshot,Ruler.frame]
    unfold narrow at l
    exact h _ (by omega) (by omega)
  intro a
  refine ⟨((expected ..).mp a).1,?_⟩
  intro i j k
  have h := (matchWord g).mpr a (i-↑(date p e)) (by unfold ray;omega) (by omega)
  rwa [Ruler.frame,Int.sub_add_cancel] at h

end Rule30.TrackPairRead.Snapshot

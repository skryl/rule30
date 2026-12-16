import Rule30.CouplerBeaconResult
import Rule30.CompassQueueFlareEdit
import Rule30.Front

/-! A nonhalting input actually reaches unboundedly many quiet
samples. One-site interventions below are separate runs. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state)
open Return (table prog begin atStep out standing)
open Weave (Machine clock)
open Queue (launch panel Panel)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)

variable {w : List α} {u P : Word} {b : Bool} {j : Nat}

theorem continues (r : a.Represents c w u)
    (f : Safe c w) (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (d : ¬Halts (Track.step c) (·=[]) w) (i : Nat) :
    ∃k,i≤k ∧ ((machine (a.program c)).state (false,u) k).1=true := by
  induction i generalizing w u with
  | zero =>
    obtain ⟨h,t,p⟩ := command a c ne (w:=w) (f 0 (a.active c r)) r
    exact ⟨h+1,Nat.zero_le _,by rw [p.register]⟩
  | succ i ih =>
    obtain ⟨h,t,p⟩ := command a c ne (w:=w) (f 0 (a.active c r)) r
    have e : kind c w≠.halt := by
      intro z
      exact d ⟨1,by rw [iterateSource,iterateSource,Track.step,z]⟩
    obtain ⟨j,y,m⟩ := ih (next a c p e) (fun i => f (i+1)) (by
      rintro ⟨n,z⟩
      exact d ⟨n+1,z⟩)
    exact ⟨h+2+j,by omega,by rw [Machine.advance,p.finish,m]⟩

open Weave.Counter (Program)
open Weave.Counter.Small (symbols)
variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem quiet (d : ¬Halts (Two.step p) (Two.stopped p) s) (i : Nat) :
    ∃k,i≤k ∧ ((machine (Binary.payload p)).state (false,Binary.word p s) k).1=true ∧
      let j := commandAt (symbols m) (Binary.payload p) (Binary.word p s) k
      Fires (Binary.payload p) (Binary.word p s) j true ∧
      ∀n,watch (Binary.payload p) (Binary.word p s) j n (Binary.row p s)=false := by
  obtain ⟨f,z⟩ := Weave.Counter.Small.correct p s
  have r := (symbols m).represents (Weave.Counter.Small.machine p) (Weave.Counter.Small.present s)
  obtain ⟨k,h,e⟩ := continues _ _ r f (Weave.Counter.Small.nonempty p) (mt z.mp d) i
  have t := active _ _ r f (Weave.Counter.Small.nonempty p) (mt z.mp d) k e
  exact ⟨k,h,e,t,reading t⟩

def edit (P u : Word) (j : Nat) :=
  Queue.Flare.Copy.flip (run (seed (machine P) u) (time P u j 0)) (port P j (time P u j 0))

theorem shifted (P u : Word) (j n : Nat) :
    time P u j 0≤time P u j n := by
  apply Nat.mul_le_mul_left
  unfold stamp
  omega

theorem veto (f : Fires P u j b) (n : Nat) :
    run (edit P u j) (time P u j n-time P u j 0) (port P j (time P u j n))=b := by
  have g : Rightmost (edit P u j) (run (seed (machine P) u) (time P u j 0))
      (port P j (time P u j 0)) := by
    constructor
    · simp [edit,Queue.Flare.Copy.flip]
    intro i l
    rw [edit,Queue.Flare.Copy.flip,if_neg (by omega)]
  have z := shifted P u j n
  have y := (g.after (time P u j n-time P u j 0)).1
  rw [←run_add,Nat.add_sub_of_le z,
    show port P j (time P u j 0)+↑(time P u j n-time P u j 0:Nat)=port P j (time P u j n)
      by unfold port;omega,←watch,reading f] at y
  rw [Bool.eq_not_of_ne y, Bool.not_not]

end Rule30.Coupler.Beacon

import Rule30.CouplerBeaconTap

/-! Equivalence for a two-counter program of any finite size.
The observation still has an externally chosen moving sweep clock.
No claim of an autonomously activated stationary receiver is made. -/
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

def commandAt (P u : Word) (k : Nat) := clock (table P) (false,u) k+offset a

def Seen (P u : Word) (n : Nat) (x : Row) :=
  ∃ k, ((machine P).state (false,u) k).1=true ∧ watch P u (commandAt a P u k) n x=true

variable {P u v : Word} {w : List α} {k : Nat} {b : Bool}

theorem fired (y : (machine P).state (false,u) k=(true,v))
    (x : v[cell a]?=some b) : Fires P u (commandAt a P u k) b := by
  apply exposed a _ x
  rw [begin,table,Machine.reached,y]

theorem active (r : a.Represents c w u)
    (f : Safe c w) (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (d : ¬Halts (Track.step c) (·=[]) w)
    (k : Nat) (y : ((machine (a.program c)).state (false,u) k).1=true) :
    Fires (a.program c) u (commandAt a (a.program c) u k) true := by
  let t := (machine (a.program c)).state (false,u) k
  have h : (machine (a.program c)).state (false,u) k=(true,t.2) := Prod.ext y rfl
  exact fired a h (highOnly a c ne r f d k h)

theorem exhausted (r : a.Represents c w u)
    (f : Safe c w) (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (d : Halts (Track.step c) (·=[]) w) :
    ∃ k, ((machine (a.program c)).state (false,u) k).1=true ∧
      Fires (a.program c) u (commandAt a (a.program c) u k) false := by
  obtain ⟨i,t,h,e⟩ := (reports a c ne r f).mpr d
  exact ⟨i,by rw [h],fired a h e⟩

theorem correct (r : a.Represents c w u)
    (f : Safe c w) (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) (n : Nat) :
    Seen a (a.program c) u n (seed (machine (a.program c)) u) ↔
      Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨j,h,e⟩
    apply Classical.byContradiction
    intro d
    rw [reading (active a c r f ne d j h)] at e
    contradiction
  intro d
  obtain ⟨j,h,e⟩ := exhausted a c r f ne d
  exact ⟨j,h,reading e n⟩

open Weave.Counter (Program)
open Weave.Counter.Small (symbols)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem two (n : Nat) :
    Seen (symbols m) (Binary.payload p) (Binary.word p s) n (Binary.row p s) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨f,d⟩ := Weave.Counter.Small.correct p s
  exact (correct _ _ ((symbols m).represents _ (Weave.Counter.Small.present s))
    f (Weave.Counter.Small.nonempty p) n).trans d

theorem event (d : Halts (Two.step p) (Two.stopped p) s) :
    ∃ k, ((machine (Binary.payload p)).state (false,Binary.word p s) k).1=true ∧
      let j := commandAt (symbols m) (Binary.payload p) (Binary.word p s) k
      Fires (Binary.payload p) (Binary.word p s) j false ∧
      ∀n,watch (Binary.payload p) (Binary.word p s) j n (Binary.row p s)=true := by
  obtain ⟨f,z⟩ := Weave.Counter.Small.correct p s
  obtain ⟨k,h,e⟩ := exhausted _ _
    ((symbols m).represents _ (Weave.Counter.Small.present s)) f
    (Weave.Counter.Small.nonempty p) (z.mpr d)
  exact ⟨k,h,e,reading e⟩

end Rule30.Coupler.Beacon

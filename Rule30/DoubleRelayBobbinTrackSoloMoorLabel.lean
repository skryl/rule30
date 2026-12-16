import Rule30.DoubleRelayBobbinTrackSoloMoorLiteral

/-! The trial persists with arbitrarily many extra timing bits on the same two fixed choices. The common placement depends on this free word, while the amount of silence also depends on which input was installed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

namespace Trial

def label (u : Word) := shared++u

def left (u : Word) : Int := -1049351-↑(8388608*pack u)
def quiet (u : Word) (b : Bool) := silence b+8388608*pack u
def tickAt (u : Word) (b : Bool) := quiet u b+33
def install (u : Word) (b : Bool) := board p (label u) (input b)

theorem address (u : Word) : pack (label u)=4097+32768*pack u := by
  simp only [label,shared,List.cons_append,List.nil_append,Drift.pack,Bool.toNat_true,
    Bool.toNat_false]
  omega

theorem different {u v : Word} (l : pack u≠pack v) (b : Bool) :
    tickAt u b≠tickAt v b := by unfold tickAt quiet;omega

theorem unbounded (k : Nat) :
    ∃u,∀b,k≤quiet u b := by
  refine ⟨List.replicate k false++[true],fun b => ?_⟩
  have a := Drift.tall (List.replicate k false)
  rw [List.length_replicate] at a
  have z := Nat.lt_two_pow_self (n:=3*k)
  unfold quiet
  omega

theorem fits (u : Word) (b : Bool) : Fits (label u) (input b) := by
  have a := fit b
  unfold Fits at a ⊢
  rw [address]
  have q : pack shared=4097 := by decide +kernel
  omega

theorem align (u : Word) (b : Bool) :
    release p (label u) (input b)=quiet u b ∧ west p (label u)=left u := by
  have y := Moor.silence p (fits u b)
  rw [P,address] at y
  have t := Moor.silence p (fit b)
  rw [P,show pack shared=4097 by decide +kernel,(timings b).1] at t
  rw [west,P,g,address,quiet,left]
  omega

theorem together (u : Word) :
    Center.Edge (install u true) (left u) ∧ Center.Edge (install u false) (left u) ∧
    ∀t,Carrier.Agree (left u+8)
      (Carrier.ray (install u true) t) (Carrier.ray (install u false) t) := by
  have k : width p=8 := by rw [width,payload];rfl
  rw [←(align u true).2]
  exact ⟨edge p (fits u true),edge p (fits u false),fun t =>
    by simpa only [k] using common p (fits u true) (fits u false) t⟩

private theorem compare_offset (u : Word) (b : Bool)
    (h : Queue.launch 0 (input b)+delay (label u) (input b) =
      Queue.launch 0 (input b)+delay shared (input b)+2^7*(256*pack u)) :
    seen p (delay (label u) (input b)) (input b) 33=
      seen p (delay shared (input b)) (input b) 33 := by
  have v := Drift.compare p h
  have t : tick p (east p) 7=33 := aperture
  rw [t,decide_eq_false (show 256*pack u%2≠1 by omega)] at v
  exact (show ∀x y : Bool,(x ^^ y)=false → x=y by decide) _ _ v

theorem at_site (u : Word) (b : Bool) :
    run (install u b) (tickAt u b) 0=b := by
  have h : Queue.launch 0 (input b)+delay (label u) (input b) =
      Queue.launch 0 (input b)+delay shared (input b)+2^7*(256*pack u) := by
    have r := fit b
    unfold Fits at r
    rw [delay,delay,address,show pack shared=4097 by decide +kernel]
    have q : pack shared=4097 := by decide +kernel
    omega
  have a := compare_offset u b h
  unfold tickAt
  rw [←(align u b).1]
  have y := raw b
  rw [←(timings b).1,column,run_add] at y
  rw [run_add]
  exact a.trans y

end Trial

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo

import Rule30.CouplerGatePattern

/-! The phase-aligned raw head window detects exactly a controller
halt. On the positive branch a genuine nonempty skip command is
part of the witness. On an infinite execution every matched pair
runs the full program rewrite. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
variable {P u : Word} {w : List α} {s : Nat → Bool}

theorem armed (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w)
    (d : Halts (Track.step c) (·=[]) w) :
    ∃i,Beacon.Fires (a.program c) u (8*i+12+Beacon.offset a) false ∧
      ∀s, Reads (a.program c) u s → window (Beacon.offset a) s (8*i)=true := by
  obtain ⟨k,v,h,e⟩ := (Beacon.reports a c ne r f).mpr d
  have y : (epoch (a.program c) u k).1=true := by rw [epoch,h]
  have z : (epoch (a.program c) u k).2≠[] := by
    rw [epoch,h]
    intro l
    change v=[] at l
    rw [l,List.getElem?_nil] at e
    contradiction
  obtain ⟨j,m,t⟩ := before (nonempty a c) y z
  have g := Beacon.fired a h e
  have x : Beacon.commandAt a (a.program c) u k=j+12+Beacon.offset a :=
    congrArg (·+Beacon.offset a) t
  rw [x] at g
  have i : 8*(j/8)=j := by have := m.1;omega
  refine ⟨j/8,by rwa [i],fun s q => ?_⟩
  rw [i,valid a q m.1 g.1]
  exact ⟨m,triggered q g⟩

theorem rewrites (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w)
    (d : ¬Halts (Track.step c) (·=[]) w) {j : Nat} (m : Marker (a.program c) u j) :
    Beacon.Fires (a.program c) u (j+12+Beacon.offset a) true := by
  obtain ⟨k,l,e⟩ := matchOnly (nonempty a c) (endless a c ne r f d) m
  rw [←l]
  exact Beacon.active a c r f ne d k e

theorem correct (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w) (q : Reads (a.program c) u s) :
    reports (Beacon.offset a) s ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨i,e⟩
    apply Classical.byContradiction
    intro d
    obtain ⟨m,y⟩ := (valid a q (by omega) (allLive (endless a c ne r f d) _)).mp e
    rw [triggered q (rewrites a c ne r f d m)] at y
    contradiction
  intro d
  obtain ⟨i,_,g⟩ := armed a c ne r f d
  exact ⟨i,g s q⟩

theorem unbounded (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w)
    (d : ¬Halts (Track.step c) (·=[]) w) (n : Nat) :
    ∃ i,n≤i ∧ Marker (a.program c) u (8*i) ∧
      Beacon.Fires (a.program c) u (8*i+12+Beacon.offset a) true := by
  have z := endless a c ne r f d
  have l (k : Nat) : k≤date (a.program c) u k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := List.length_pos_iff.mpr (z k)
      rw [duration,chunk,List.length_append,Weave.length]
      omega
  obtain ⟨k,y,e⟩ := Beacon.continues a c r f ne d (8*n+12)
  obtain ⟨j,m,h⟩ := before (nonempty a c) e (z k)
  have p := l k
  have q := m.1
  exact ⟨j/8,by omega,by rw [show 8*(j/8)=j by omega];exact ⟨m,rewrites a c ne r f d m⟩⟩

end Rule30.Coupler.Gate

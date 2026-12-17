import Rule30.TrackQuorumBankPrefix

/-! A Boolean on a finite list, including the western-edge check.
On valid compiler inputs the check does not move the report date.
On a damaged stream, changing just the final bit of a reporting
prefix prevents acceptance at that date. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def inspect (p : CTS.Program) (a : List Bool) :=
  check p a && marker p (fun i => a[i]?.getD false) (a.length-1)

def liveMarker (z : Bool) (d : Device) :=
  (Probe.sweep (z,d.east.testBit 0) d.reader.view.data d.reader.view.high).1

variable {p : CTS.Program} {f g : Stream} {s n t : Nat}

theorem atLive (p : CTS.Program) (w : Word) (l : Probe.extent p w≤s) (n : Nat) :
    let a := trace p w
    liveMarker (a (s+n+1)) (iterate p a s n)=marker p a (s+n+1) := by
  dsimp only
  rw [online,Probe.online,liveMarker,marker,Nat.add_sub_cancel]
  change (Probe.sweep (restore p (trace p w) (s+n+1))
    (Probe.meter (restore p (trace p w)) s n).data
    (Probe.meter (restore p (trace p w)) s n).high).1=_
  have e := Probe.edge p w
  have y : Probe.size (s+n) (Probe.extent p w)≤s+n := by unfold Probe.size;omega
  rw [trace,pair,Probe.trace,Probe.streaming e l,
    Probe.top_at (Probe.occupied e (by omega)) (Probe.bound e) y,Probe.record]
  dsimp only
  rw [if_pos (by omega)]

theorem markerPrefix (p : CTS.Program) (h : ∀u,u≤t → f u=g u) :
    marker p f t=marker p g t := by
  rw [marker,marker,stored p h,stored p (t:=t-1) (f:=f) (g:=g) (fun i l => h i (by omega))]

theorem inspectBit (p : CTS.Program) (f : Stream) (t : Nat) :
    inspect p (input f t)=true ↔ verified p f t := by
  have l : (input f t).length=t+1 := List.length_ofFn
  rw [inspect,Bool.and_eq_true,accepts,l,Nat.add_sub_cancel,verified]
  have h (i : Nat) (a : i≤t) : (input f t)[i]?.getD false=f i := by
    rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
    simp only [input,List.getElem_ofFn]
  rw [markerPrefix p h]

theorem rejects (a : ∀u,u<t → f u=g u) (b : f t≠g t)
    (h : inspect p (input f t)=true) : inspect p (input g t)=false :=
  Bool.eq_false_iff.mpr fun e => detected a b ((inspectBit ..).mp h) ((inspectBit ..).mp e)

theorem exact (P w : Word) (a : ∃v,w=true::v) (t : Nat) :
    let p := Shape.table P
    inspect p (input (trace p w) t)=true ↔ alarm p (trace p w) t := by
  obtain ⟨v,rfl⟩ := a
  dsimp only
  rw [inspectBit]
  exact ⟨And.left,fun h => ⟨h,genuine h⟩⟩

theorem fixedVerified (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program M) (Two.CM.start M s))
    (∃t,inspect Fixed.source (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (exact Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program M) (Two.CM.start M s))))))).trans (fixed M s)

theorem twinVerified (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program M) (Two.CM.start M s)
    (∃t,inspect Twin.Fixed.program (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (exact Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program M) (Two.CM.start M s)))))).trans (twin M s)

end Rule30.TrackQuorum.Bank

import Rule30.QueueDialAriaWrite

/-! Every bounded compiled Track report has both a direct raw-voltage veto and a strictly western receipt veto. Only the second leaves the future raw source ray intact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000
open Cantor (layout boost pace count address slot bundle delay row stride crossing)
open TrackSignal.West (Contact PairHit)


variable (P w : Word) (h j : Nat)
local notation "input" => Weave.input

def directLine := splice (trace (row P w h) 2)
  (trace (Flare.Copy.flip (panel P w h j 34) (point P w h j 34)) 2) (moment P w h j 34)

theorem directVeto (l : j≤h) :
    panel P w h j 34 (point P w h j 34)=true ∧ Quiet (directLine P w h j) := Cantor.veto P w h j l

theorem directValue (l : j≤h) (v : Word) (k : Nat) :
    volts P w h j 34 v k=v.headD true := direct P w h j 34 l (by decide) v k

def active (p : Int) :=
  let x := input w
  let t := lane P x h j p
  let c := clock P x h j t
  let s := date P x h j t j
  let z := moment P x h j p
  let u := date P x h j t (j+1)
  t<143 ∧ parse c (raw (program P)).length (frame (row P x h) s) j ten=true ∧
    s+pace P x h*2^j=z ∧ c.tap (j+1)+↑z=point P x h j p ∧
    z<crossing P x h j ∧ crossing P x h j<u ∧
    parse c (raw (program P)).length (frame (row P x h) u) (j+1) Cantor.written=true

theorem writing (p : Int) (l : j≤h) (e : Cantor.Warn P w j)
    (a : live (program P) (input w) (j+1)) : active P w h j p := by
  let x := input w
  let t := lane P x h j p
  have b : live (program P) x j := fun i q => a i (by omega)
  have y := Cantor.output P w j e
  exact ⟨small P x h j p,(reading P x h j t j b _ _).mpr ⟨rfl,y.1.symm⟩,
    (write P w h j t l e).1,by rw [rank];rfl,
    Nat.lt_trans (bounded P x h j p l) (Cantor.later P x h j l),
    within P w h j t l e,(reading P x h j t (j+1) a _ _).mpr ⟨rfl,y.2.symm⟩⟩

def linked :=
  let x := input w
  let s := panel P x h j 139
  let i := point P x h j 139
  let u := crossing P x h j
  let z := Cantor.site P x h j
  j≤h ∧ Cantor.Warn P w j ∧
    active P w h j 34 ∧ active P w h j 139 ∧
    panel P x h j 34 (point P x h j 34)=true ∧ Quiet (directLine P x h j) ∧
    s i=true ∧ Contact s i ∧ Rule30.step s (i-1)=true ∧
    Rule30.step (TrackSignal.West.off s i) (i-1)=false ∧
    Quiet (column P x h j) ∧
    run (row P x h) u z=true ∧ test P x h j u z=true ∧ Cantor.trial P x h j u z=false ∧
    Hit (trace (row P x h) 2) (Cantor.due P x h)

theorem controls (l : j≤h) (a : Track.Approaches P w) (g : 0<P.length) (e : Cantor.Warn P w j) :
    linked P w h j := by
  let x := input w
  have d := (Cantor.lifetime P w j a g e).2
  have b : live (program P) x (j+1) := fun i q => d i (by omega)
  have y := receipt P x h j l
  have c : Quota.checked P x h=true := (Quota.check _ _ _).mpr ⟨j,l,(Cantor.output P w j e).1⟩
  exact ⟨l,e,writing P w h j 34 l e b,writing P w h j 139 l e b,
    (directVeto P x h j l).1,(directVeto P x h j l).2,high P x h j l,
    y.1,y.2.1,y.2.2,(veto P x h j l).2,(Cantor.sample P x h j).trans c,
    (crossingIntact P x h j l).trans c,by rw [Cantor.reversed _ _ _ _ l,c];rfl,
    (Cantor.lit P w h j l e).1⟩

theorem certified (a : Track.Approaches P w) (g : 0<P.length) :
    Quota.alarm (row P (input w) h) ↔ ∃k,linked P w h k := by
  rw [Cantor.stopped _ _ _ a g]
  exact ⟨fun ⟨k,l,e⟩ => ⟨k,controls P w h k l a g e⟩,fun ⟨k,b⟩ => ⟨k,b.1,b.2.1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aria

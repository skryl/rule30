import Rule30.QueueDialCantorTwin

/-! At the unknown genuine warning rank within the quota, the live writing head is an exact one-cell causal veto for the stationary alarm. The gate still compares input copies independently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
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


variable (P w : Word) (h j : Nat)
local notation "input" => Weave.input

theorem reference (l : j≤h) (e : Warn P w j) (a : live (program P) (input w) j) :
    let x := input w
    twinRow P x h j (address P x h j)=false ∧
    ∀r≥address P x h j,altered P x h j (moment P x h j) r=twinRow P x h j r := by
  intro x
  have b := (alternative P w h j l e a).2.2
  have y : frame (row P x h) (moment P x h j) (address P x h j)=true := (veto P x h j l).1
  have z : twinRow P x h j (address P x h j)=false := by
    have g := b.1
    rw [y] at g
    exact Bool.eq_false_iff.mpr (Ne.symm g)
  refine ⟨z,?_⟩
  intro r t
  have q := frontAt P x h j _ (Nat.le_refl _)
  by_cases f : address P x h j=r
  · rw [←f,z]
    have g := q.1
    rw [y] at g
    exact Bool.eq_false_iff.mpr g
  exact (q.2 r (by omega)).trans (b.2 r (by change address P x h j<r;omega))

def linked :=
  let x := input w
  let s := moment P x h j
  let t := lane P x h j
  let c := runner P x h j t
  let y := crossing P x h j
  let z := row P x h
  j≤h ∧ Warn P w j ∧
  (input w).length≤j ∧ t<143 ∧
  instant P x h j t j=s ∧ c.tap (j+1)+↑s=point P x h j ∧
  parse c (raw (program P)).length (frame z s) j ten=true ∧
  parse c (raw (program P)).length (twinRow P x h j) j muted=true ∧
  s<y ∧ y<instant P x h j t (j+1) ∧
  parse c (raw (program P)).length (frame z (instant P x h j t (j+1))) (j+1) written=true ∧
  run z s (point P x h j)=true ∧ run z y (site P x h j)=true ∧ trial P x h j y (site P x h j)=false ∧
  (∀m k v,¬parse c m (altered P x h j s) k (true::v)=true) ∧
  Track.Ends (Track.boundary P w) (j+30) ∧
  parse c (raw (program P)).length (frame z (instant P x h j t (j+30))) (j+30) []=true ∧
  instant P x h j t (j+30)<due P x h ∧
  Hit (trace z 2) (due P x h) ∧ Quiet (column P x h j)

theorem controls (a : Track.Approaches P w) (g : 0<P.length) (l : j≤h) (e : Warn P w j) :
    linked P w h j := by
  let x := input w
  let t := lane P x h j
  have b := small P x h j
  have f := (writes P w h j t l e).1
  obtain ⟨d,r⟩ := lifetime P w j a g e
  have z : live (program P) x j := fun i q => r i (by omega)
  have y : live (program P) x (j+1) := fun i q => r i (by omega)
  have o := output P w j e
  have p := (reading P x h j t j z _ _).mpr ⟨rfl,o.1.symm⟩
  rw [f] at p
  have c : Quota.checked P x h=true := (Quota.check _ _ _).mpr ⟨j,l,o.1⟩
  have v : tapeAt (program P) x (j+30)=[] := (d _).mpr (Nat.le_refl _)
  exact ⟨l,e,generated P w j e,b,f,by rw [rank];rfl,p,(alternative P w h j l e z).1,
    Nat.lt_trans (range P x h j l) (later P x h j l),within P w h j l e t,
    (reading P x h j t (j+1) y _ _).mpr ⟨rfl,o.2.symm⟩,
    (veto P x h j l).1,(sample P x h j).trans c,by rw [reversed _ _ _ _ l,c];rfl,
    erased P w h j l e z,d,(reading P x h j t (j+30) r _ _).mpr ⟨rfl,v.symm⟩,
    laterThan P x h j _ l b (by omega) v,(lit P w h j l e).1,(veto P x h j l).2⟩

theorem certified (a : Track.Approaches P w) (g : 0<P.length) :
    Quota.alarm (row P (input w) h) ↔ ∃k,linked P w h k := by
  rw [stopped _ _ _ a g]
  exact ⟨fun ⟨k,l,e⟩ => ⟨k,controls P w h k a g l e⟩,fun ⟨k,b⟩ => ⟨k,b.1,b.2.1⟩⟩

theorem silent (a : Track.Approaches P w) (g : 0<P.length)
    (e : ¬∃k,k≤h+30 ∧ Track.Ends (Track.boundary P w) k) :
    Quiet (trace (row P (input w) h) 2) :=
  ((route P (input w) h).2 (mt (Quota.exhausts _ _ _ a g).mp e)).1

theorem equivalent :
    Quota.alarm (row P w h) ↔ Quota.alarm (Quota.row P w h) :=
  (detects P w h).trans (Quota.localAlarm P w h).symm

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed :
    (∃d,Quota.alarm (row Track.Fixed.P (Track.Fixed.input p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  simp only [equivalent]
  exact Quota.fixed p s

theorem compiled :
    (∃d,Quota.alarm (row (Track.Binary.payload p) (Track.Binary.input p s) d)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  simp only [equivalent]
  exact Quota.compiled p s

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor

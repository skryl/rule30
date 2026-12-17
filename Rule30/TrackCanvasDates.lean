import Rule30.TrackCanvasClock
import Rule30.Plan.Horizon

/-!
Count single-bit pops on the actual eight-rule source, independently of
the station period. Two runs can empty after the same number of passes
but after different numbers of individual commands.
-/
namespace Rule30.TrackCanvas
open DoubleRelay.Bobbin
open TagRelay.Apex
open TagRelay.Apex.Beacon
open Station
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def firstVisit (p a b : Bool) := 2+2*delay p a b
def commands (p a b : Bool) : Nat :=
  if p then if a then 376 else if b then 336 else 280
  else if a && b then 376 else if a || b then 328 else 280

theorem cost (p a b : Bool) (h : ¬(p && a && b)=true) :
    Code.elapsed (startAt p a b) (firstVisit p a b)=commands p a b := by
  decide +revert +kernel

private theorem afterEmpty {p : CTS.Program} {c : CTS.Config p} (l : c.tape=[]) (n : Nat) :
    (iterateSource CTS.next c n).tape=[] := by
  induction n with
  | zero => exact l
  | succ n ih => rw [iterateSource,show CTS.next c=c by rw [CTS.next,l]];exact ih

private theorem lowerBound {p : CTS.Program} (c : CTS.Config p) (n t : Nat)
    (h : (iterateSource CTS.next c t).tape=[]) : Code.elapsed c n≤t := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have r := CTS.frontierMono c ih
    rw [CTS.frontier,CTS.frontier,Code.source,h,List.length_nil,Nat.add_zero] at r
    rw [Code.elapsed]
    exact r

theorem first (p a b : Bool) (t : Nat) :
    (iterateSource CTS.next (startAt p a b) t).tape=[] ↔
      ¬(p && a && b)=true ∧ commands p a b≤t := by
  have seen (n : Nat) : (Code.epoch (startAt p a b) n).tape=[] ↔
      ¬(p && a && b)=true ∧ firstVisit p a b≤n := by
    rw [←epoch,empty,onset,firstVisit]
  constructor
  · intro l
    obtain ⟨k,g⟩ := (Code.boundary (startAt p a b)).mp ⟨t,l⟩
    have w := ((seen k).mp g).1
    refine ⟨w,?_⟩
    rw [←cost p a b w]
    exact lowerBound _ _ _ l
  rintro ⟨g,h⟩
  rw [←cost p a b g] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Code.plus,Code.source]
  exact afterEmpty ((seen _).mpr ⟨g,Nat.le_refl _⟩) j

theorem recurring (k : Nat) :
    iterateSource CTS.next (startAt true true true) (140+96*k)=xQueue true (pending true true) := by
  have d : (xQueue true (pending true true)).tape.length=32 := rfl
  have e : (yQueue true (pending true true)).tape.length=64 := rfl
  induction k with
  | zero =>
    change iterateSource _ _ (Code.elapsed (startAt true true true) 2)=_
    rw [Code.source,Code.epoch,Code.epoch,Code.epoch]
    change Code.pass (Code.pass (xQueue true (initial true true)))=_
    rw [consumeX,consumeY,transfer]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Code.plus,ih,show 96=32+64 from rfl,Code.plus,
      ←d,Code.cycle,consumeX,←e,Code.cycle,consumeY]
    rfl

end Rule30.TrackCanvas

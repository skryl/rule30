import Rule30.TwoReachDwellBudget

/-!
A separated version. Each occupied band has an explicit positive
command site in the initial row. Only boundedly many bands differ
from the common background, even for arbitrarily large operands.
The band addresses themselves have no such bound.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (Table)
open Barrington.Uniform (values)
open Feedback.Five
open Feedback.Five.Serial (position words)
variable {m r : Nat}

theorem highs (p : Table m) (s : Ray.State m) :
    ∃ u : List Nat, u.Nodup ∧ u.length≤allowance m ∧ ∀ k, k∈u ↔ feed p s k=true := by
  obtain ⟨t,h⟩ := eventual s
  let n := Flow.count stages t
  refine ⟨(List.range n).filter (feed p s),List.Pairwise.filter _ List.nodup_range,?_,?_⟩
  · have g := all_prefixes p s n
    rw [words,List.countP_map,List.countP_eq_length_filter] at g
    exact g
  intro k
  rw [List.mem_filter,List.mem_range]
  constructor
  · exact fun v => v.2
  intro e
  exact ⟨Nat.lt_of_not_ge fun g => by rw [h p _ g] at e;contradiction,e⟩

def separated (p : Table m) (s : Ray.State m) := Serial.start (feed p s) 4
def address (k : Nat) := Serial.site (position k)
def atTick (t : Nat) := 39*position (Flow.count stages t)
def atSite (t : Nat) : Int := 5-18*↑(position (Flow.count stages t))

theorem projected (p : Table m) (s : Ray.State m) (i : Int) (hi : i<0) :
    separated p s i=(Dwell.profile i ^^
      (Serial.mask i && read p s (Flow.pin stages (Serial.index i)))) := by
  rw [separated,Serial.start,if_pos hi]
  rfl

theorem direct (p : Table m) (s : Ray.State m) (k : Nat) :
    separated p s (address k)=feed p s k := by
  rw [separated,address,Serial.start,if_pos (by unfold Serial.site;omega),Serial.positive]

theorem bands (p : Table m) (s : Ray.State m) :
    ∃ u : List Nat, u.Nodup ∧ u.length≤allowance m ∧
      (∀ k, k∈u ↔ separated p s (address k)≠Dwell.profile (address k)) ∧
      ∀ i : Int, i<0 → separated p s i≠Dwell.profile i → Serial.index i∈u := by
  obtain ⟨u,d,l,h⟩ := highs p s
  refine ⟨u,d,l,?_,?_⟩
  · intro k
    rw [h,direct,address,Serial.clear]
    cases feed p s k <;> decide
  intro i hi e
  rw [h]
  by_cases z : feed p s (Serial.index i)=false
  case neg => cases b : feed p s (Serial.index i) <;> first | rfl | contradiction
  apply False.elim
  apply e
  change read p s (Flow.pin stages (Serial.index i))=false at z
  simp [projected p s i hi,z]

theorem reported (p : Table m) (s : Ray.State m) (t : Nat) :
    run (separated p s) (atTick t) (atSite t)=false ↔
      ∃ i, Global.release m i≤t+1 ∧ stopped p (iterateSource (step p) s i) := by
  have g := (Serial.visit (feed p s) 4 (Flow.count stages t)).2
  rw [answer] at g
  have z := (g 5 (by decide)).symm
  have e (b : Bool) : (packet (Barrington.Cycle.a.effect b 4)).testBit 5=(!b) := by cases b <;> rfl
  rw [e,Recurrent.frame,
    show 13*(3*position (Flow.count stages t))=atTick t by unfold atTick;omega,
    show 0+↑(5:Nat)-6*↑(3*position (Flow.count stages t):Nat)=atSite t by unfold atSite;omega] at z
  rw [separated,z,Bool.not_eq_false',Global.accepted_iff]

theorem band_radius (s : Ray.State m) : ∃ r, ∀ p : Table m, Exterior (separated p s) r := by
  obtain ⟨t,h⟩ := eventual s
  let n := Flow.count stages t
  refine ⟨57*position n,?_⟩
  intro p i l
  have hi : i<0 := by omega
  have e : n≤Serial.index i := by
    apply Nat.le_of_not_lt
    intro z
    have g := Serial.monotone (show Serial.index i+1≤n by omega)
    have a := (Serial.located hi).1
    omega
  rw [separated,Serial.start,if_pos hi,Serial.tape,h p _ e]
  simp

theorem recovered {p : Table m} {s : Ray.State m} (e : Exterior (separated p s) r) :
    Silent (feed p s) (r/57+1) := by
  intro k h
  have l : address k < -(r:Int) := by
    have := Serial.enough k
    unfold address Serial.site
    omega
  rw [← direct,e _ l,address,Serial.clear]

theorem separated_check {p : Table m} {s : Ray.State m}
    (e : Exterior (separated p s) r) :
    run (separated p s) (atTick (r/57)) (atSite (r/57))=false ↔
      Halts (step p) (stopped p) s := by
  have c := Flow.bound stages (r/57)
  have h : Silent (feed p s) (Flow.count stages (r/57)) := fun j l => recovered e j (by omega)
  rw [decided h,sample,reported]

end Rule30.Two.Reach.First.Resident

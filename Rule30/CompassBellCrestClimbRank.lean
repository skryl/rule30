import Rule30.CompassBellCrestClimbSeparate

/-!
The direct frame reader uses only signed ranks and a phase
clock. A delimiter has zero rank and shifts the phase by a
full period. These identities include misaligned starts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (colours)

def weight : Letter → Int
  | some true => 1
  | some false => -1
  | none => 0

def mass (u : Tape) := (u.map weight).sum
def amount (q : Phase) := mass (copies q)
def tone (s q : Phase) : Int :=
  match (q.val+7-s.val%7)%7 with
  | 0 => 1
  | 1 => -1
  | _ => 0

def rank (d : Phase → Int) (q : Phase) (w : Word) : Int :=
  ((colours target q w).map d).sum

def lane (q : Phase) (r : Int) := Aligned.shift target q (7*(r%2).toNat)
def scale (q : Phase) (r : Int) := (5*r+↑(q.val/7))/2

theorem laneZero (q : Phase) : lane q 0=q := Aligned.still _ _ _ (by decide)

theorem laneAdd (q : Phase) (r t : Int) : lane (lane q r) t=lane q (r+t) := by
  apply Fin.ext
  change ((q.val+7*(r%2).toNat)%14+7*(t%2).toNat)%14=(q.val+7*((r+t)%2).toNat)%14
  omega

theorem relative (q : Phase) (r : Int) : tone (lane q r)=tone q := by
  have e : (lane q r).val%7=q.val%7 := by
    change (q.val+7*(r%2).toNat)%14%7=q.val%7
    omega
  funext z;unfold tone;rw [e]

theorem weighted (q : Phase) (x : Letter) :
    tone q (atOne q x)=weight x ∧ tailAt q x=lane q (weight x) := by
  rcases x with _|(_|_) <;> revert q <;> decide +kernel

theorem sumHits (q : Phase) (u : Tape) :
    ((hits q u).map (tone q)).sum=mass u := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := weighted q x
    specialize ih (tailAt q x)
    rw [b,relative] at ih
    rw [hits,List.map_cons,List.sum_cons,a,b,ih];rfl

theorem phaseEnd (q : Phase) (u : Tape) : finalPhase q u=lane q (mass u) := by
  induction u generalizing q with
  | nil => exact (laneZero q).symm
  | cons x u ih =>
    rw [finalPhase,ih,(weighted q x).2,laneAdd];rfl

theorem massAppend (u v : Tape) : mass (u++v)=mass u+mass v := by
  induction u with
  | nil => simp [mass]
  | cons x u ih =>
    change weight x+mass (u++v)=weight x+mass u+mass v
    rw [ih,Int.add_assoc]

theorem total (qs : List Phase) : mass (writes qs)=(qs.map amount).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,←ih,show writes (q::qs)=copies q++writes qs from rfl,
      massAppend];rfl

theorem offset (s q : Phase) (r : Int) :
    let u := target.prog.rules q
    rank (tone s) (lane s r) u=amount q ∧
    Aligned.shift target (lane s r) u.length=lane s (r+amount q) := by
  change rank (tone s) (lane s r) (feed (copies q))=amount q ∧
    Aligned.shift target (lane s r) (feed (copies q)).length=_
  rw [rank,read,ending,phaseEnd,laneAdd]
  have e := sumHits (lane s r) (copies q)
  rw [relative] at e
  exact ⟨e,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path

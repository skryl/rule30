import Rule30.ForwardSoloTrack

/-!
An internal empty read is a timing signal only. The pair
immediately performs one more search. Its end precedes the next
opening strictly, including the physical delay of that search.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Queue (budget)
open Pulse (Word)
open ForwardTandem (Film)
open ForwardBounce (Search Desk Survey AtLevel point scale level)
open ForwardLocal (now rate total)

variable {L : Film} {O d n : Nat} {H : Search} {R : Desk → Prop} {a : Desk}
  {w : Word} {late : Bool}

theorem System.approach (s : System L O d H R) (g : R a)
    (h : O+a.time=point late n w) (bit : Bool) :
    ∃ b c j, Survey H a b ∧ now d a<now d b ∧ H b c j ∧
      ForwardLocal.probe d b c j ∧ c.time-b.time=8*scale n w ∧
      now d c<budget d (a.time+discount late bit*scale n w) := by
  obtain ⟨b,v,p,q⟩ := scan s.follows g h
  have l := terminal late n w
  rw [←q] at l
  obtain ⟨c,i,_,m⟩ := s.follows.obtainNext p l
  have r := s.back.hop p i
  have u := s.fast.early p l r
  have pow : 2^(3+level n w)=8*scale n w := by rw [Nat.pow_add];rfl
  rw [pow,rate d 8] at u
  rw [q,pow] at m
  have f := total d c O
  rw [m,ForwardDuet.times,rate d 8,rate d (if late then 24 else 8)] at f
  refine ⟨b,c,_,v,positive (s.back.survey g v).1,i,r,by omega,?_⟩
  have z : O+(a.time+discount late bit*scale n w)=point true n (w++[bit]) := by
    rw [←Nat.add_assoc,h,shift]
  have j := congrArg (budget d) z
  change budget d _=budget d (ForwardBounce.date n (w++[bit])) at j
  conv at j => lhs; rw [ForwardDuet.times]
  conv at j =>
    rhs
    rw [ForwardBounce.date_stage,ForwardDuet.times,ForwardBounce.scale_put,rate d 16,rate d 8]
  cases late <;> simp only [Bool.false_eq_true,if_true,if_false] at f <;> omega

end Rule30.ForwardSolo

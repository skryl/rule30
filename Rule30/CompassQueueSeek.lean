import Rule30.CompassQueueProbe

/-!
The trial time bounds the number of pops and every starting ray
searched. No external bound on the length of the tape is needed.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Pulse (Word)
variable (q : Panel)

theorem popBound {x : Word} {j k t : Nat} {b : Option Bool}
    (a : q.Pop (q.deck j x) k b t) : k<t := by
  have u : ∀ c, j<skip j c := by
    intro c
    have : j<2^j := Nat.lt_two_pow_self
    unfold skip;split <;> omega
  cases x with
  | nil =>
    obtain ⟨rfl,_,rfl⟩ := q.uniquePop a (q.endMark j)
    exact u _
  | cons c x =>
    obtain ⟨rfl,_,rfl⟩ := q.uniquePop a (q.symbol j c x)
    exact u _

theorem surviving {w : Word} {j k t : Nat} {b : Bool}
    (a : q.Pop (q.deck j w) k (some b) t) :
    ∃ v, q.after (q.deck j w) t=q.deck (j+3) v := by
  cases w with
  | nil =>
    have := (q.uniquePop a (q.endMark j)).2.1
    contradiction
  | cons c w =>
    obtain ⟨_,_,rfl⟩ := q.uniquePop a (q.symbol j c w)
    exact ⟨w,q.advance ..⟩

theorem endBound {w : Word} {j k t : Nat} (a : q.Search (q.deck j w) k t) : k<t := by
  obtain ⟨g,e⟩ := q.measured a
  have u := (range j w).2
  rw [←g] at u
  rw [Nat.pow_add,show 2^2=4 by decide] at e
  have : k<2^k := Nat.lt_two_pow_self
  omega

def seek : Nat → Row → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1, x, k, t =>
    q.popAt x k none t || someUpTo t fun j => someUpTo t fun a => someBit fun b =>
      q.popAt x j (some b) a && seek n (q.after x a) k (t-a)

theorem seekCheck {n t : Nat} (h : t<n) (j : Nat) (w : Word) (k : Nat) :
    q.seek n (q.deck j w) k t=true ↔ q.Search (q.deck j w) k t := by
  induction n generalizing j w t with
  | zero => omega
  | succ n ih =>
    simp only [seek,Bool.or_eq_true,anyBound,anyBit,Bool.and_eq_true,q.readPop]
    constructor
    · rintro (z|⟨i,_,a,g,b,p,u⟩)
      · exact .stop z
      have f := q.popBound p
      obtain ⟨v,r⟩ := q.surviving p
      rw [r,ih (by omega)] at u
      rw [←r] at u
      have e := Search.more p u
      rwa [Nat.add_sub_of_le g] at e
    intro e
    cases e with
    | stop a => exact .inl a
    | @more _ i b a _ u p v =>
      have f := q.popBound p
      obtain ⟨w',r⟩ := q.surviving p
      refine .inr ⟨i,by omega,a,by omega,b,p,?_⟩
      rw [r,Nat.add_sub_cancel_left,ih (by omega)]
      rwa [←r]

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel

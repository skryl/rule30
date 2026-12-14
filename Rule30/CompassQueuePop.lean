import Rule30.CompassQueueLaunch

/-!
Head, data, and empty: the start ray is found by a finite blank
band ending at one. At the first clearance of that band, a zero
on the next ray means a one on the tape. Otherwise one more
clearance and a one-cell reading distinguish zero from empty.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Pulse (Word)
variable (q : Panel)

def Pop (x : Row) (j : Nat) (b : Option Bool) (t : Nat) : Prop :=
  q.touch x j ∧ ∃ a, q.First x (q.clear j) a ∧
    let y := q.after x a
    if y (q.tap (j+1)) then
      ∃ c, q.First y (q.clear (j+1)) c ∧ t=a+c ∧
        b=(if q.after y c (q.tap (j+2)) then none else some false)
    else t=a ∧ b=some true

theorem uniquePop {x : Row} {j k : Nat} {b c : Option Bool} {t u : Nat}
    (a : q.Pop x j b t) (v : q.Pop x k c u) : j=k ∧ b=c ∧ t=u := by
  have e := q.unique a.1 v.1
  subst k
  obtain ⟨_,r,p,f⟩ := a
  obtain ⟨_,s,g,h⟩ := v
  have d := q.firstUnique p g
  subst s
  dsimp only at f h
  split at f
  · rename_i z
    rw [if_pos z] at h
    obtain ⟨i,pi,rfl,rfl⟩ := f
    obtain ⟨l,pl,rfl,rfl⟩ := h
    rw [q.firstUnique pi pl]
    exact ⟨rfl,rfl,rfl⟩
  rename_i z
  rw [if_neg z] at h
  rw [f.1,f.2,h.1,h.2]
  exact ⟨rfl,rfl,rfl⟩

theorem one (j : Nat) (w : Word) :
    q.Pop (q.deck j (true::w)) j (some true) (skip j true) := by
  refine ⟨q.touched ..,2^j,q.firstClear (aligned ..),?_⟩
  dsimp only
  rw [show q.after (q.deck j (true::w)) (2^j)=q.deck (j+3) w from q.advance ..,
    (q.nextRay j w).1,if_neg (by decide)]
  exact ⟨rfl,rfl⟩

theorem zero (j : Nat) (w : Word) :
    q.Pop (q.deck j (false::w)) j (some false) (skip j false) := by
  have a : q.after (q.deck j (false::w)) (2^j)=q.stream (2^(j+1)*(2*(1+2*body w)+1)) := by
    rw [deck,q.clock,pause]
  have b : q.after (q.after (q.deck j (false::w)) (2^j)) (2^(j+1))=q.deck (j+3) w := by
    rw [←q.plus]
    exact q.advance ..
  refine ⟨q.touched ..,2^j,q.firstClear (aligned ..),?_⟩
  dsimp only
  rw [show q.after (q.deck j (false::w)) (2^j) (q.tap (j+1))=true by
    rw [a];exact (q.tagged ..).2,if_pos rfl]
  refine ⟨2^(j+1),?_,rfl,?_⟩
  · rw [a];exact q.firstClear (Nat.dvd_mul_right ..)
  rw [b,(q.nextRay j w).2,if_neg (by decide)]

theorem endMark (j : Nat) :
    q.Pop (q.deck j []) j none (skip j false) := by
  have a : q.after (q.deck j []) (2^j)=q.deck (j+1) [] := by
    rw [deck,q.clock,deck,vacant,vacant,repeated]
  have b : q.after (q.deck (j+1) []) (2^(j+1))=q.deck (j+2) [] := by
    rw [deck,q.clock,deck,vacant,vacant,repeated]
  refine ⟨q.touched ..,2^j,q.firstClear (aligned ..),?_⟩
  dsimp only
  rw [a,(q.touched ..).2,if_pos rfl]
  refine ⟨2^(j+1),q.firstClear (aligned ..),rfl,?_⟩
  rw [b,(q.touched ..).2,if_pos rfl]

theorem symbol (j : Nat) (b : Bool) (w : Word) :
    q.Pop (q.deck j (b::w)) j (some b) (skip j b) := by
  cases b
  · exact q.zero ..
  exact q.one ..

theorem emptyTest (j : Nat) (w : Word) :
    (∃ i t, q.Pop (q.deck j w) i none t) ↔ w=[] := by
  constructor
  · rintro ⟨i,t,h⟩
    cases w with
    | nil => rfl
    | cons b w =>
      have v := (q.uniquePop h (q.symbol j b w)).2.1
      contradiction
  rintro rfl
  exact ⟨_,_,q.endMark j⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel

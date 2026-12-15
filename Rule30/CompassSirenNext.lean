import Rule30.CompassSirenPhysical

/-!
The old end address plus four gives a direct single-cell
flag test. Read at the first later clearance. The criterion
needs no payload comparison on this row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Queue (Panel body limit launch)

def Response (q : Panel) (x : Row) (k t : Nat) :=
  q.First x (q.clear (k+4)) t ∧ q.after x t (q.tap (k+4))=false

theorem between (k s n : Nat) (a : 0<s) (b : s≤2^k) (e : 2*(n/2)=n) :
    2^(k+4)*(n/16)<s+2^k*n ∧ s+2^k*n<2^(k+4)*(n/16+1) := by
  have l := Nat.mul_le_mul_left (2^k) (show 16*(n/16)≤n by omega)
  have r := Nat.mul_le_mul_left (2^k) (show n≤16*(n/16)+14 by omega)
  rw [Nat.mul_add] at r
  rw [Nat.pow_add,show 2^4=16 from rfl,Nat.mul_succ (2^k*16) (n/16),Nat.mul_assoc]
  omega

theorem nextClear (q : Panel) (j m s : Nat)
    (l : 2^j*m<s) (r : s<2^j*(m+1)) :
    let d := 2^j*(m+1)-s
    q.First (q.stream s) (q.clear j) d ∧
      q.after (q.stream s) d (q.tap j)=decide (m%2=0) := by
  have f : q.after (q.stream s) (2^j*(m+1)-s)=q.stream (2^j*(m+1)) := by
    rw [q.clock,Nat.add_sub_of_le (Nat.le_of_lt r)]
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · rw [f,q.reset]
    exact Nat.dvd_mul_right ..
  · intro i pos lt
    rw [Bool.eq_false_iff,Ne,q.clock,q.reset]
    rintro ⟨k,h⟩
    have u : m<k := Nat.lt_of_mul_lt_mul_left (by omega : 2^j*m<2^j*k)
    have v : k<m+1 := Nat.lt_of_mul_lt_mul_left (by omega : 2^j*k<2^j*(m+1))
    omega
  rw [f,q.active,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem raw (q : Panel) (j : Nat) (u v : Word) :
    let k := limit j u
    let a := body v/16
    let x := q.deck j (u++v)
    let d := 2^(k+4)*(a+1)-launch j (u++v)
    q.First x (q.clear (k+4)) d ∧
      q.after x d (q.tap (k+4))=decide (a%2=0) := by
  have b := Queue.range j u
  have h := between (limit j u) (launch j u) (body v) b.1 b.2 (Queue.twice v)
  have f : launch j (u++v)=launch j u+2^(limit j u)*body v := by
    rw [Queue.added,Nat.add_comm]
  rw [←f] at h
  exact nextClear q _ _ _ h.1 h.2

theorem reads (q : Panel) (j : Nat) (u v : Word) :
    (∃ t, Response q (q.deck j (u++v)) (limit j u) t) ↔ body v/16%2=1 := by
  have g := raw q j u v
  dsimp only at g
  constructor
  · rintro ⟨t,a,b⟩
    rw [q.firstUnique a g.1,g.2,decide_eq_false_iff_not] at b
    omega
  intro e
  exact ⟨_,g.1,g.2.trans (decide_eq_false (by omega))⟩

theorem ordinaryBit (w : Word) : body (encode w)/16%2=0 := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [first,body,body]
    cases b <;> simp [Bool.toNat] <;> omega

theorem markerBit : body flag/16%2=1 := rfl

theorem outputs (p : Plan.Target) (i : (target p).Phase) (b : Bool) :
    let v := if b then (target p).prog.rules i else []
    v=flag ∨ ∃ w, v=encode w := by
  cases b with
  | false => exact Or.inr ⟨[],rfl⟩
  | true =>
    change rule p i=flag ∨ ∃ w, rule p i=encode w
    unfold rule
    split
    · split
      · exact Or.inl rfl
      exact Or.inr ⟨_,rfl⟩
    split
    · exact Or.inr ⟨[],rfl⟩
    exact Or.inl rfl

theorem decides (p : Plan.Target) (q : Panel) (j : Nat) (u : Word)
    (i : (target p).Phase) (b : Bool) :
    let v := if b then (target p).prog.rules i else []
    (∃ t, Response q (q.deck j (u++v)) (limit j u) t) ↔ v=flag := by
  dsimp only
  rw [reads]
  refine ⟨?_,fun g => by rw [g];exact markerBit⟩
  intro h
  rcases outputs p i b with e|⟨w,e⟩
  · exact e
  rw [e,ordinaryBit] at h
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Siren

import Rule30.CompassQueueSearch

/-!
The appendant is represented by a finite count of clearances. The
count depends only on the fixed program entry. The scale depends
on the physical end ray found by Search.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)

def signals (v : Word) := body v/2

theorem emptyCount (v : Word) : signals v=0 ↔ v=[] := by
  cases v with
  | nil => simp [signals,body]
  | cons b w => simp [signals,body];omega

theorem count {v : Word} (h : signals v≠0) : 2≤signals v := by
  cases v with
  | nil => exact False.elim (h rfl)
  | cons b w => rw [signals,body];omega

theorem total {v : Word} (h : signals v≠0) (k : Nat) :
    2^(k+2)+2^(k+1)*(signals v-2)=2^k*body v := by
  have u := count h
  have a : 2*signals v=body v := twice v
  rw [Nat.pow_add 2 k 2,Nat.pow_succ 2 k,Nat.mul_assoc,←Nat.mul_add,
    show 2^2+2*(signals v-2)=body v by omega]

namespace Panel
variable (q : Panel)

def Marks (j : Nat) : Nat → Row → Nat → Prop
  | 0, _, t => t=0
  | m+1, x, t => ∃ u d, q.First x (q.clear j) u ∧ t=u+d ∧ Marks j m (q.after x u) d

theorem marks {j s : Nat} (h : 2^j ∣ s) (m t : Nat) :
    q.Marks j m (q.stream s) t ↔ t=2^j*m := by
  induction m generalizing s t with
  | zero => simp [Marks]
  | succ m ih =>
    have u := q.firstClear h
    have a := ih (Nat.dvd_add h (Nat.dvd_refl (2^j)))
    rw [Marks,Nat.mul_succ]
    constructor
    · rintro ⟨v,d,p,rfl,r⟩
      have e := q.firstUnique p u
      subst v
      rw [q.clock] at r
      rw [(a d).mp r,Nat.add_comm]
    refine fun e => ⟨2^j,2^j*m,u,by omega,?_⟩
    rw [q.clock]
    exact (a _).mpr rfl

end Panel
end Rule30.Rotor.Front.Pair.Compass.Queue

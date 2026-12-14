import Rule30.CompassQueueMarks

/-!
The final contact compares the suffix-launch band with the current
band. Only that comparison uses past data from the unbounded queue.
Both the width and the contents are obtained from the orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Pulse (Word)
variable (q : Panel)

def Extend (x : Row) (m t : Nat) : Prop :=
  if m=0 then t=0 else
    ∃ k a e r, q.Search x k a ∧ q.Marks (k+1) (m-2) (q.after x a) e ∧
      q.Restore x k (q.after (q.after x a) e) r ∧ t=a+e+r

theorem markLaunch {j k a : Nat} {w v : Word} (h : signals v≠0)
    (g : q.Search (q.deck j w) k a) :
    q.Marks (k+1) (signals v-2) (q.after (q.deck j w) a) (2^(k+1)*(signals v-2)) ∧
    q.after (q.after (q.deck j w) a) (2^(k+1)*(signals v-2))=q.stream (2^k*body v) := by
  rw [q.landed g,q.clock,total h]
  exact ⟨(q.marks (Nat.pow_dvd_pow 2 (by omega : k+1≤k+2)) _ _).mpr rfl,rfl⟩

theorem restoreLaunch {j k a : Nat} {w : Word} (v : Word)
    (g : q.Search (q.deck j w) k a) :
    q.Restore (q.deck j w) k (q.stream (2^k*body v)) (launch j w) := by
  have p := range j w
  exact q.firstRestore (Nat.dvd_mul_right ..) p.1 (by rw [(q.measured g).1];exact p.2)

theorem exactExtension (j : Nat) (w v : Word) (t : Nat) :
    q.Extend (q.deck j w) (signals v) t ↔ t=2^(limit j w)*body v := by
  rw [Extend]
  split
  · rename_i e
    rw [(emptyCount v).mp e,body,Nat.mul_zero]
  rename_i h
  constructor
  · rintro ⟨k,a,e,r,g,u,p,rfl⟩
    have z := q.measured g
    have f := q.landed g
    rw [f,q.marks (Nat.pow_dvd_pow 2 (by omega : k+1≤k+2))] at u
    subst e
    rw [(q.markLaunch h g).2] at p
    have := q.firstUnique p (q.restoreLaunch v g)
    rw [←z.1]
    have := total h k
    omega
  intro e
  obtain ⟨a,g,z⟩ := q.search j w
  obtain ⟨u,f⟩ := q.markLaunch h g
  refine ⟨_,_,_,launch j w,g,u,?_,?_⟩
  · rw [f]
    exact q.restoreLaunch v g
  have := total h (limit j w)
  omega

theorem appended (j : Nat) (w v : Word) :
    q.after (q.deck j w) (2^(limit j w)*body v)=q.deck j (w++v) := by
  rw [deck,q.clock,deck,added,Nat.add_comm]

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel

import Rule30.RingOrbit
import Rule30.RingSet

/-!
An independently writable row of latches on every doubling. Each old
control is a single bit. The new even contact reports its control and
the adjacent contact reports the inclusive OR from all earlier latches.
-/
namespace Rule30.RingScan
open Carry

def loc (j p k : Nat) := j+2*p*k

def any (u : Tape) : Nat → Bool
  | 0 => false
  | k+1 => any u k || u k

def patch (x : Tape) (j p : Nat) (u : Tape) : Nat → Tape
  | 0 => x
  | m+1 => replace (patch x j p u m) (loc j p m) (!u m)

variable {x y u : Tape} {j p k i m n : Nat} {s : Source}

theorem loc_step (j p k : Nat) : loc j p (k+1)=loc j p k+2*p := by
  rw [loc,loc,Nat.mul_succ,Nat.add_assoc]

theorem loc_le (j p : Nat) (h : k≤m) : loc j p k≤loc j p m :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem untouched (x : Tape) (j p : Nat) (u : Tape) (m : Nat)
    (h : ∀ k<m,i≠loc j p k) : patch x j p u m i=x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [patch,replace,if_neg (h m (by omega)),ih (fun k hk => h k (by omega))]

theorem written (x : Tape) (j : Nat) (hp : 0<p) (u : Tape) (hk : k<m) :
    patch x j p u m (loc j p k)=(!u k) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [patch,replace]
    by_cases eq : k=m
    · subst m;exact if_pos rfl
    have h := loc_le j p (show k+1≤m by omega)
    rw [loc_step] at h
    rw [if_neg (by omega),ih (by omega)]

theorem between (x : Tape) (j p k : Nat) (u : Tape) (m : Nat)
    (lo : loc j p k<i) (hi : i<loc j p (k+1)) : patch x j p u m i=x i := by
  apply untouched
  intro r _
  by_cases h : r≤k
  · have a := loc_le j p h
    omega
  have a := loc_le j p (show k+1≤r by omega)
  omega

theorem cross (e : s.edge n≤i) (hi : i≤j) (z : Bool)
    (key : state y i=s.phase n i z) (same : ∀ r,i≤r → r<j → y r=s.tape n r) :
    state y j=s.phase n j z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => exact key
  | succ k ih =>
    rw [← Nat.add_assoc,state,ih (by omega) (fun r l h => same r l (by omega)),
      same _ (by omega) (by omega),phase_step (s:=s) (by omega)]

theorem triggers (d : s.Doubles n) (t : s.Trigger n j) (ge : s.edge (n+1)+2≤j)
    (k : Nat) : s.Trigger n (loc j (s.size n) k) := by
  induction k with
  | zero => exact t
  | succ k ih =>
    rw [loc_step]
    exact ih.again d (by unfold loc;omega)

theorem controls (d : s.Doubles n) (t : s.Trigger n j) (ge : s.edge (n+1)+2≤j)
    (u : Tape) (m : Nat) (k : Nat) (lt : k<m) :
    let a := loc j (s.size n) k
    let y := patch (s.tape n) j (s.size n) u m
    y a=(!u k) ∧ y (a+1)=false ∧
    scan y a=u k ∧ scan y (a+1)=any u (k+1) := by
  let y := patch (s.tape n) j (s.size n) u m
  let f := loc j (s.size n)
  have p := (ring s n).least.1
  have r := far (s:=s) n
  have e (k : Nat) : s.edge n≤f k := by unfold f loc;omega
  have w (k : Nat) (lt : k<m) : y (f k)=(!u k) := written _ _ p _ lt
  have z (k : Nat) : y (f k+1)=false := by
    rw [show y (f k+1)=s.tape n (f k+1) from between _ j _ k _ _ (by unfold f;omega)
       (by rw [loc_step];unfold f;omega)]
    exact (triggers d t ge k).zero
  have step (k : Nat) (lt : k<m) (h : state y (f k)=s.phase n (f k) (any u k)) :
      state y (f k+2)=s.phase n (f k+2) (any u (k+1)) := by
    change state y (f k+1+1)=_
    rw [state,state,h,w _ lt,z]
    exact ((triggers d t ge k).output (e k) (any u k) (u k)).1
  have key (k : Nat) (le : k≤m) :
      state y (f k)=s.phase n (f k) (any u k) := by
    induction k with
    | zero =>
      change state y j=state (s.tape n) j
      apply before
      intro r hr
      exact untouched _ j _ _ _ (fun k _ => by unfold loc;omega)
    | succ k ih =>
      have a : f (k+1)=f k+2*s.size n := loc_step _ _ _
      apply cross (i:=f k+2) (by have := e k;omega) (by omega)
        _ (step k (by omega) (ih (by omega)))
      exact fun _ l h => between _ j _ k _ _ (by unfold f at l;omega) h
  have a := key k (by omega)
  have b := triggers d t ge k
  refine ⟨w k lt,z k,?_,?_⟩
  · change (state y (f k+1)).bit=_
    rw [state,a,w _ lt]
    unfold f
    cases any u k <;> cases u k <;> simp only [b.base,b.other] <;> rfl
  change (state y (f k+2)).bit=_
  rw [step k lt a]
  exact (b.output (e k) (any u (k+1)) false).2

end Rule30.RingScan

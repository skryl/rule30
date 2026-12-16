import Rule30.TrackHeartbeatSparse

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Two unrelated sparse clocks leave a common interval
long enough to test both periodic backgrounds. -/

def Near (f : Nat → Nat) (u W : Nat) := ∃j,f j≤u+W ∧ u≤f j+W

def Count (f : Nat → Nat) (k u : Nat) := ∀j,j<k → f j≤u

variable {f g : Nat → Nat}

theorem Sparse.min (a : Sparse f) (b : Sparse g) : Sparse (fun i => Min.min (f i) (g i)) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,r⟩ := b
  refine ⟨max p q,fun j => ?_⟩
  change 8^j≤Min.min (f (j+1)) (g (j+1))*max p q
  by_cases e : f (j+1)≤g (j+1)
  · rw [Nat.min_eq_left e]
    exact Nat.le_trans (h j) (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.min_eq_right (Nat.le_of_not_ge e)]
  exact Nat.le_trans (r j) (Nat.mul_le_mul_left _ (by omega))

theorem Count.advance {n u t v W : Nat} (r : Count f n u)
    (o : Ordered f) (l : u+W<t) (e : t+W≤v) (d : Near f t W) :
    Count f (n+1) v := by
  obtain ⟨k,a,b⟩ := d
  have m : n≤k := Nat.le_of_not_gt fun z => by have := r k z;omega
  intro j h
  exact Nat.le_trans (o j k (by omega)) (by omega)

def Cover (f g : Nat → Nat) (C W T : Nat) :=
  ∀s,T≤s → ∃t,s≤t ∧ t≤2*s+C ∧ (Near f t W ∨ Near g t W)

def cutoff (u : Nat) : Nat → Nat
  | 0 => u
  | j+1 => 2*cutoff u j+u

theorem estimate (u j : Nat) : cutoff u j+u=2^j*(2*u) := by
  induction j with
  | zero => simp [cutoff,Nat.two_mul]
  | succ j ih =>
    rw [cutoff,Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc,←ih]
    omega

theorem count {C W T : Nat} (o : Ordered f) (r : Ordered g) (q : Cover f g C W T)
    (n : Nat) : let u:=2*T+3*W+C+2
                ∃j k,j+k=n ∧ Count f j (cutoff u n) ∧ Count g k (cutoff u n) := by
  let u:=2*T+3*W+C+2
  induction n with
  | zero => exact ⟨0,0,rfl,fun _ h => by omega,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨j,k,y,a,b⟩ := ih
    let s := cutoff u n+W+1+T
    obtain ⟨t,l,e,d⟩ := q s (by unfold s;omega)
    have lo : cutoff u n+W<t := by unfold s at l;omega
    have hi : t+W≤cutoff u (n+1) := by rw [cutoff];unfold s u at *;omega
    have grow : cutoff u n≤cutoff u (n+1) := by omega
    rcases d with d|d
    · exact ⟨j+1,k,by omega,a.advance o lo hi d,fun i h => Nat.le_trans (b i h) grow⟩
    exact ⟨j,k+1,by omega,fun i h => Nat.le_trans (a i h) grow,b.advance r lo hi d⟩

theorem gapPair (o : Ordered f) (r : Ordered g) (a : Sparse f) (b : Sparse g)
    (C W T : Nat) : ¬Cover f g C W T := by
  intro h
  let u:=2*T+3*W+C+2
  apply incompatible (a.min b)
  refine ⟨2*(2*u),fun n => ?_⟩
  obtain ⟨j,k,y,p,q⟩ := count o r h (2*n+1)
  have t : min (f n) (g n) ≤ cutoff u (2*n+1) := by
    by_cases x : n<j
    · exact Nat.le_trans (Nat.min_le_left ..) (p n x)
    exact Nat.le_trans (Nat.min_le_right ..) (q n (by omega))
  have z := estimate u (2*n+1)
  rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_assoc] at z
  have w : cutoff u (2*n+1)+u=4^n*(2*(2*u)) := z
  omega

end Rule30.TrackHeartbeat

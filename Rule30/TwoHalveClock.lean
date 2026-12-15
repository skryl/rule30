import Rule30.TwoHalveTape

/-!
Rows used for pass k. After consuming e units at scale 2^k, the
head is at original unary index 2^k e. A nonzero test advances
one stride. At zero the even case begins a new pass at twice the
old stride. The terminal cases give either silence or a unique hit.
-/
namespace Rule30.Two.Halve

variable {m n k x y e i j : Nat} {z : Row}

def scan (m k e : Nat) := tick m k (2^k*e)

def stride (k : Nat) := 128*2^k

theorem distance (m k e : Nat) : scan m k (e+1)=scan m k e+stride k := by
  simp only [scan,tick,point,Nat.mul_succ,stride,← Nat.add_assoc,Nat.mul_add]

theorem long (k : Nat) : 1<stride k := by
  have := Nat.pow_pos (n:=k) (by decide : 0<2)
  unfold stride;omega

structure At (m n k x e : Nat) (z : Row) : Prop where
  row : Ready m n z
  fit : n≤m
  limit : k≤m.log2
  mass : n=2^k*e+2^k*x

theorem At.le (a : At m n k x e z) : 2^k*e≤n := by have := a.mass;omega

theorem At.test (a : At m n k x e z) :
    positive (run z (scan m k e))=decide (0<x) := by
  rw [scan,read a.row a.fit a.le a.limit,decide_eq_decide]
  rw [a.mass]
  have h : 0<2^k := Nat.pow_pos (by decide)
  simp [Nat.mul_pos_iff_of_pos_left h]

theorem At.debit (a : At m n k (x+1) e z) : At m n k x (e+1) z :=
  ⟨a.row,a.fit,a.limit,by have := a.mass;rw [Nat.mul_succ] at this;rw [Nat.mul_succ];omega⟩

theorem At.closed (a : At m n k 0 e z) : 2^k*e=n := by
  simpa using a.mass.symm

theorem At.next (a : At m n k 0 (2*(y+1)) z) : At m n (k+1) (y+1) 0 z := by
  have b := a.closed
  rw [← Nat.mul_assoc,← Nat.pow_succ] at b
  have l := Nat.le_trans (Nat.le_mul_of_pos_right (2^(k+1)) (Nat.succ_pos y))
    (Nat.le_trans (Nat.le_of_eq b) a.fit)
  have hm : m≠0 := by have := Nat.pow_pos (n:=k+1) (by decide : 0<2);omega
  exact ⟨a.row,a.fit,(Nat.le_log2 hm).mpr l,by simp only [Nat.mul_zero,Nat.zero_add];exact b.symm⟩

theorem At.early (a : At m n k x e z) (t : Nat)
    (l : scan m k e≤t) (v : t<tick m k n+59) : ¬alarm.fires (run z t) := by
  rw [event a.row a.fit]
  rintro ⟨r,_,rfl⟩
  by_cases g : r<k
  · have := before m a.fit g (2^k*e)
    unfold scan at l;omega
  by_cases d : k<r
  · have := before m a.fit d n;omega
  rw [show r=k by omega] at v;omega

theorem At.moving (a : At m n k (x+1) e z) (t : Nat) (v : t<stride k) :
    ¬alarm.fires (run (run z (scan m k e)) t) := by
  rw [← run_add]
  have s := a.debit.le
  have r := distance m k e
  apply a.early _ (by omega)
  have u : scan m k (e+1)≤tick m k n := by unfold scan tick point;omega
  omega

theorem At.turn (a : At m n k 0 (2*(y+1)) z) :
    scan m k (2*(y+1))<scan m (k+1) 0 ∧
    ∀ t, scan m k (2*(y+1))≤t → t<scan m (k+1) 0 → ¬alarm.fires (run z t) := by
  unfold scan
  rw [a.closed,Nat.mul_zero]
  have g := before m a.fit (show k<k+1 by omega) 0
  refine ⟨by omega,?_⟩
  intro t l r
  rw [event a.row a.fit]
  rintro ⟨i,h,rfl⟩
  by_cases e : k<i
  · have c := Nat.mul_le_mul_left (width m) (show k+1≤i by omega)
    unfold tick point at *
    omega
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show i≤k by omega)
  have c := Nat.mul_lt_mul_of_pos_left (show 1<2*(y+1) by omega) (Nat.pow_pos (n:=k) (by decide : 0<2))
  rw [Nat.mul_one,a.closed] at c
  omega

theorem At.accept (a : At m n k 0 1 z) :
    alarm.fires (run z (scan m k 1+59)) ∧
    ∀ t<59, ¬alarm.fires (run (run z (scan m k 1)) t) := by
  refine ⟨(event a.row a.fit _).mpr ⟨k,by simpa using a.closed.symm,by rw [scan,a.closed]⟩,?_⟩
  intro t l
  rw [← run_add]
  exact a.early _ (by omega) (by unfold scan;rw [a.closed];omega)

theorem At.empty (a : At m n k 0 0 z) : ¬alarm.eventually z := by
  rintro ⟨t,u⟩
  obtain ⟨r,b,_⟩ := (event a.row a.fit _).mp u
  have h := a.closed
  rw [Nat.mul_zero] at h
  have := Nat.pow_pos (n:=r) (by decide : 0<2)
  omega

theorem At.odd (a : At m n k 0 (2*(y+1)+1) z) : ¬alarm.eventually z := by
  rintro ⟨t,u⟩
  obtain ⟨r,b,_⟩ := (event a.row a.fit _).mp u
  have p := Nat.pow_pos (n:=k) (by decide : 0<2)
  by_cases l : r≤k
  · have h := Nat.pow_le_pow_right (by decide : 0<2) l
    have d := Nat.mul_lt_mul_of_pos_left (show 1<2*(y+1)+1 by omega) p
    rw [Nat.mul_one,a.closed] at d
    omega
  obtain ⟨j,rfl⟩ : ∃ j,r=k+(j+1) := ⟨r-k-1,by omega⟩
  rw [Nat.pow_add,Nat.pow_succ] at b
  have := Nat.mul_left_cancel p (a.closed.trans b)
  omega

end Rule30.Two.Halve

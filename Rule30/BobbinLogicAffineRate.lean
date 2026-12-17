import Rule30.BobbinLogicAffineMachine

/-! At least three sweeps per two base-five divisions, apart from
an explicit allowance for the change of layout. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
set_option Elab.async false

theorem slope {M : Machine} {cost : Nat → Nat} {d : Nat} (p : 0<d)
    (a : Performs M (d * ·) cost) (k : Nat) :
    let H := total cost 0 k
    d^k ≤ M.B * 5^(H-H/3) := by
  let H := total cost 0 k
  let r := H-H/3
  let t := point M.B H 0
  let n := 5^r*t
  have u := path a (fun _ x => Nat.mul_pos p x) k n
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
  have v (i : Nat) : rise (d * ·) n i=d^i*n := by
    induction i with
    | zero => rw [rise,Nat.pow_zero,Nat.one_mul]
    | succ i ih => rw [rise,Nat.pow_succ',ih,Nat.mul_assoc]
  rw [v,show d^k*n=5^r*(d^k*t) from Nat.mul_left_comm ..] at u
  obtain ⟨A,pos,few,_,b⟩ := rigid (H:=H) (r:=r) (e:=5^r) (b:=0) (t:=t)
    (by unfold r;omega) (Nat.lt_succ_self _) (Nat.add_zero _) u
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos pos (Nat.pow_pos (by decide))) b)
    (Nat.mul_le_mul_right _ few)

theorem rate {M : Machine} {cost : Nat → Nat} (d b : Nat)
    (a : Performs M ((5^d) * ·) cost) (h : M.B ≤ 5^b) (k : Nat) :
    3*(d*k) ≤ 2*(total cost 0 k) + 3*b + 2 := by
  let H := total cost 0 k
  have e := Nat.le_trans (slope (Nat.pow_pos (by decide)) a k) (Nat.mul_le_mul_right _ h)
  rw [←Nat.pow_add,←Nat.pow_mul] at e
  have v : d*k ≤ b+(H-H/3) := (Nat.pow_le_pow_iff_right (by decide : 1<5)).mp e
  unfold H at v
  omega

theorem noSingle {M : Machine} : ¬Performs M (5 * ·) (fun _ => 1) := by
  intro a
  have e (i : Nat) : i ≤ 5^i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have p : 0 < 5^i := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  have f (k j : Nat) : total (fun _ => 1) j k=k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [total,ih,Nat.add_comm]
  have w := rate (M:=M) (cost:=fun _ => 1) 1 M.B a (e M.B) (3*M.B+3)
  rw [f] at w
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Affine

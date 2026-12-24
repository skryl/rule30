import Rule30.CouplerStripeSwitchClock

/-! A finite list of temporal words predicts the first permanently
low site east of a station, independently of the remaining row. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def column (p i : Nat) := (p >>> (7*i))%128

def Profile (p d a b : Nat) :=
  2≤d ∧ column p 0=0 ∧ column p 1=a ∧ column p (d-1)=b ∧ column p d=0 ∧
    ∀i : Fin (d-1),0<column p (i.val+1) ∧
      Rule (column p i.val) (column p (i.val+1)) (column p (i.val+2))

instance (p d a b : Nat) : Decidable (Profile p d a b) := by unfold Profile;infer_instance

theorem small (p i : Nat) : column p i<128 := Nat.mod_lt _ (by decide)

structure First (x : Row) (k l : Int) (s b : Nat) : Prop where
  ahead : k<l-1
  low : Wave x (l-1) s 0
  source : Wave x (l-2) s b
  prior : ∀j : Int,k≤j → j<l-1 → ∀t,s≤t → ∃u,t≤u ∧ u<t+7 ∧ ray x u j=true

variable {x : Row} {k l : Int} {s t a b d p : Nat}

theorem First.wait (h : First x k l s b) (w : s≤t) : First x k l t b :=
  ⟨h.ahead,h.low.wait w,h.source.wait w,
    fun j x y u z => h.prior j x y u (Nat.le_trans w z)⟩

theorem First.write (h : First x k l s b) (z : s≤t) :
    ray x (t+1) l=(ray x t l ^^ bit b t) := by
  rw [Carrier.advance,h.low t z,zero,h.source t z,localRule,Bool.false_or,Bool.xor_comm]

theorem Profile.each (f : Profile p d a b) (h : Station x k s a)
    (i : Nat) (z : i<d) :
    Wave x (k+↑i-1) (s+7*i) (column p i) ∧
      Wave x (k+↑i) (s+7*i) (column p (i+1)) := by
  induction i with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.add_zero,
      f.2.1,f.2.2.1] using h
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    obtain ⟨c,g⟩ := f.2.2.2.2.2 ⟨i,by omega⟩
    refine ⟨?_,?_⟩
    · rw [show k+↑(i+1:Nat)-1=k+↑i by omega]
      exact v.wait (by omega)
    rw [show s+7*(i+1)=s+7*i+7 by omega]
    apply force _ _ g (small _ _) c (small _ _)
    · rw [show k+↑(i+1:Nat)-2=k+↑i-1 by omega]
      exact u
    rw [show k+↑(i+1:Nat)-1=k+↑i by omega]
    exact v

theorem Profile.first (f : Profile p d a b) (h : Station x k s a) :
    First x k (k+↑d) (s+7*(d-1)) b := by
  have w := f.1
  obtain ⟨u,v⟩ := f.each h (d-1) (by omega)
  rw [show k+↑(d-1:Nat)=k+↑d-1 by omega,show d-1+1=d by omega,f.2.2.2.2.1] at v
  rw [show k+↑(d-1:Nat)-1=k+↑d-2 by omega,f.2.2.2.1] at u
  refine ⟨by omega,v,u,?_⟩
  intro j a b t y
  let i := (j-k).toNat
  have z : i<d-1 := by unfold i;omega
  have e : 0<column p (i+1) := (f.2.2.2.2.2 ⟨i,z⟩).1
  obtain ⟨m,g,r,c⟩ := high _ e (small _ _) t
  have o := (f.each h i (by omega)).2 m (by omega)
  rw [show k+↑i=j by unfold i;omega] at o
  exact ⟨m,g,r,o.trans c⟩

end Rule30.WriteChain.Switch

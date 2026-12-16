import Rule30.QueueVetoStrideTransfer

/-! The distance to a second unit gap, across gaps of size two,
is exactly the power of two dividing the first tap period. -/
namespace Rule30.QueueVeto.Stride
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)

variable (c : Clock)

/-- A single unit gap, followed by m consecutive two-cell gaps. -/
def Run (j m : Nat) :=
  c.tap (j+1)=c.tap j-1 ∧ ∀i<m, c.tap (j+1+i+1)=c.tap (j+1+i)-2

theorem order {h a j m : Nat} (s : c.P=h*2^a) (odd : h%2=1) (e : Run c j m) :
    ∃ d, d+2^(a+j)=2^(a+(j+1+m))+m ∧
      ∀t,diff h (east c (j+1+m)) d t=true := by
  induction m with
  | zero =>
    refine ⟨2^(a+j),?_,adjacent c s j e.1⟩
    rw [Nat.add_zero,Nat.add_zero,←Nat.add_assoc,Nat.pow_succ,Nat.mul_two]
  | succ m ih =>
    obtain ⟨d,r,u⟩ := ih ⟨e.1,fun i l => e.2 i (by omega)⟩
    refine ⟨2^(a+(j+1+m))+1+d,?_,transfer c s odd u (e.2 m (by omega))⟩
    rw [show a+(j+1+(m+1))=a+(j+1+m)+1 by omega,Nat.pow_succ]
    omega

theorem length {h a j m : Nat} (s : c.P=h*2^a) (odd : h%2=1) (e : Run c j m) :
    m<2^(a+j) ∧
    (c.tap (j+1+m+1)=c.tap (j+1+m)-1 ↔ m+1=2^(a+j)) := by
  obtain ⟨d,r,u⟩ := order c s odd e
  obtain ⟨b,q⟩ := test c s odd u
  rw [q]
  omega

theorem oddPart {n : Nat} (p : 0<n) : ∃h a,n=h*2^a ∧ h%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases u : n%2=1
    · exact ⟨n,0,by simp,u⟩
    obtain ⟨h,a,e,d⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨h,a+1,?_,d⟩
    rw [Nat.pow_succ,←Nat.mul_assoc,←e]
    omega

theorem triple (j : Nat) (g : c.tap (j+1)=c.tap j-1) :
    c.tap (j+2)=c.tap j-2 ↔ (c.P*2^j)%2=1 := by
  obtain ⟨h,a,s,b⟩ := oddPart c.positive
  have z := (length c s b (j:=j) (m:=0) ⟨g,by intro i l;omega⟩).2
  rw [Nat.add_zero,g,show c.tap j-1-1=c.tap j-2 by omega] at z
  rw [z,s,Nat.mul_assoc,←Nat.pow_add]
  cases a+j with
  | zero => simpa using b
  | succ r =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem separation {j m : Nat} (e : Run c j m)
    (g : c.tap (j+1+m+1)=c.tap (j+1+m)-1) : 2^j≤m+1 := by
  obtain ⟨h,a,s,b⟩ := oddPart c.positive
  rw [(length c s b e).2.mp g]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Rule30.QueueVeto.Stride

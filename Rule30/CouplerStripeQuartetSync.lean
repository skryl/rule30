import Rule30.CouplerStripeQuartetStrip

/-! A common stream on the source tap determines the entire
controller through the neighboring write. The rows can differ at
every cell farther east at the start. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def Linked (x y : Row) (s t : Nat) (k l : Int) (i d : Nat) :=
  ∀u,d≤u → ray x (s+u) (k+↑i)=ray y (t+u) (l+↑i)

variable {x y : Row} {s t P i d : Nat} {k l : Int}

theorem Linked.after (a : Linked x y s t k l i d)
    (b : Linked x y s t k l (i+1) d)
    (z : Often x s (k+↑(i+1:Nat)) P) :
    Linked x y s t k l (i+2) (d+(2*P+20)) := by
  obtain ⟨j,p,r,f⟩ := z (s+d) (by omega)
  let v := j-s
  have u : d≤v := by unfold v;omega
  have h : ray x (s+v) (k+↑(i+1:Nat))=true := by
    rw [show s+v=j by unfold v;omega,f]
  have g (n : Nat) (q : v≤n) :
      ray x (s+(n+1)) (k+↑(i+2:Nat))=ray y (t+(n+1)) (l+↑(i+2:Nat)) := by
    obtain ⟨r,rfl⟩ : ∃r,n=v+r := ⟨n-v,by omega⟩
    clear q
    induction r with
    | zero =>
      rw [Nat.add_zero v,←Nat.add_assoc s v,←Nat.add_assoc t v,Carrier.advance,Carrier.advance y,
        show k+↑(i+2:Nat)-2=k+↑i by omega,show l+↑(i+2:Nat)-2=l+↑i by omega,
        show k+↑(i+2:Nat)-1=k+↑(i+1:Nat) by omega,show l+↑(i+2:Nat)-1=l+↑(i+1:Nat) by omega,
        a _ u,←b _ u,h]
      simp [localRule]
    | succ r ih =>
      rw [Nat.add_succ v,←Nat.add_assoc,←Nat.add_assoc,Carrier.advance,Carrier.advance y,
        show k+↑(i+2:Nat)-2=k+↑i by omega,show l+↑(i+2:Nat)-2=l+↑i by omega,
        show k+↑(i+2:Nat)-1=k+↑(i+1:Nat) by omega,show l+↑(i+2:Nat)-1=l+↑(i+1:Nat) by omega,
        a _ (by omega),b _ (by omega),ih]
  intro w m
  rw [show w=w-1+1 by omega]
  exact g (w-1) (by unfold v;omega)

theorem Source.sync (h : Source x s k P) (g : Source y t l P)
    (z : P%6=2 ∨ P%6=4) (a : ∀u,ray x (s+u) k=ray y (t+u) l)
    (i : Nat) (v : i≤9) : Linked x y s t k l i (8*(2*P+20)) := by
  have q (n : Nat) (b : n≤8) :
      Linked x y s t k l n (n*(2*P+20)) ∧
      Linked x y s t k l (n+1) (n*(2*P+20)) := by
    induction n with
    | zero =>
      constructor
      · intro u _
        simp only [Int.natCast_zero,Int.add_zero,a]
      intro u _
      exact (h.stays (by omega)).trans (g.stays (by omega)).symm
    | succ n ih =>
      obtain ⟨r,u⟩ := ih (by omega)
      rw [Nat.succ_mul]
      exact ⟨fun w l => u _ (by omega),r.after u (h.lit z _ (by omega) (by omega))⟩
  by_cases b : i=9
  · subst i
    exact (q 8 (by decide)).2
  intro j d
  exact (q i (by omega)).1 j (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) d)

end Rule30.WriteChain.Quartet

import Rule30.CouplerStripeSelectBankResponseLoop

/-! Different words, or opposite input bits, necessarily
choose different first-return operations at any selected higher rank.
Each operation then repeats on its own output. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Cascade (index wake settledAt)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
attribute [local irreducible] Carrier.ray

def Operation (x : Row) (s m u : Nat) (a : Bool) :=
  let j := index x s m
  let p := interval m
  Reuse x j p (s+u) a ∧ ∀r,∃i,i≤1 ∧ run x j p (s+u+p*i) r a

variable {x y : Row} {s t n m u : Nat} {w v : Word} {q b a : Bool}

theorem holds (h : installed x s n w q) (l : n<m)
    (c : settledAt x s m≤s+u) (g : bit x s m u=a) : Operation x s m u a :=
  ⟨routine (live h m) c g,free (live h m) (period h m l) c g⟩

theorem choose (h : installed x s n w q) (g : installed y t n v b) (l : n<m)
    (c : ready x y s t m≤u) (e : ¬Quartet.Same n w v q b) :
    ∃i a,u≤i ∧ i<u+interval m ∧ Operation x s m i a ∧ Operation y t m i (!a) := by
  obtain ⟨i,r,d,k⟩ := separates h g l c e
  unfold ready at c
  refine ⟨i,bit x s m i,r,d,holds h l (by omega) rfl,holds g l (by omega) ?_⟩
  exact (show ∀x y : Bool,x≠y → y=(!x) by decide) _ _ k

theorem program {f : Bool → Row} {w : Word} {d : Bool → Bool} {e : Bool}
    (h : ∀z,installed (f z) s n w (d z ^^ e)) (l : n<m)
    (a : d false≠d true) (c : ready (f false) (f true) s s m≤u) :
    ∃i k,u≤i ∧ i<u+interval m ∧ ∀z,Operation (f z) s m i (d z ^^ k) := by
  have b : ¬Quartet.Same n w w (d false ^^ e) (d true ^^ e) :=
    fun f => a (Bool.xor_left_inj.mp f.1)
  obtain ⟨i,b,r,n,y,z⟩ := choose (h false) (h true) l c b
  refine ⟨i,(d false ^^ b),r,n,?_⟩
  intro t
  cases t with
  | false => rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor];exact y
  | true =>
    rw [(show ∀q r b : Bool,q≠r → (r ^^ (q ^^ b))=(!b) by decide) _ _ _ a]
    exact z

end Rule30.WriteChain.Select.Bank.Response

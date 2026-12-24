import Rule30.CouplerStripeSelectBankResponseCycle

/-! Iterating the first restoration starts each new operation
on exactly the command that was emitted on the previous one. Either
initial bit is obtained within one half-period. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

def bitAt (r a : Bool) : Nat → Bool
  | 0 => r
  | k+1 => bitAt r a k ^^ a

def run (x : Row) (j p t : Nat) (r a : Bool) :=
  ∃d,0<d ∧ d≤p ∧ ∀k,
    let v := t+delay p a*k
    Step x j p v d a ∧ ray x v j=bitAt r a k ∧
      Relay.Emits x j v (v+d) (bitAt r a (k+1)) ∧
      ray x (v+delay p a) j=bitAt r a (k+1)

variable {x : Row} {s j t p : Nat} {a : Bool}

theorem size (p : Nat) (a : Bool) : p ∣ delay p a := by
  cases a
  · exact ⟨2,by change p+p=p*2;omega⟩
  exact ⟨1,(Nat.mul_one p).symm⟩

theorem execute (h : Live x s j p) (e : Exact x j p) (l : s+p≤t)
    (g : changed x j p t=a) : run x j p t (ray x t j) a := by
  obtain ⟨d,u,v,b⟩ := routine h l g
  obtain ⟨y,c⟩ := size p a
  have f (k : Nat) : Step x j p (t+delay p a*k) d a := by
    apply step h e (by omega) v
    rw [c,Nat.mul_assoc]
    exact b _
  have z (k : Nat) : ray x (t+delay p a*k) j=bitAt (ray x t j) a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,(f k).renewed.2.1.2,ih,bitAt]
  refine ⟨d,u,v,fun k => ⟨f k,z k,?_,?_⟩⟩
  · rw [bitAt,←z k]
    exact (f k).fresh
  rw [(f k).renewed.2.1.2,z,bitAt]

theorem free (h : Live x s j p) (e : Exact x j p) (l : s+p≤t)
    (g : changed x j p t=a) (r : Bool) : ∃i,i≤1 ∧ run x j p (t+p*i) r a := by
  by_cases d : ray x t j=r
  · exact ⟨0,by decide,by rw [←d];exact execute h e l g⟩
  have v : ray x (t+p) j=r :=
    (h.active.flips _ (by omega)).trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ d)
  exact ⟨1,by decide,by rw [Nat.mul_one,←v];exact execute h e (by omega) ((invariant h l).trans g)⟩

end Rule30.WriteChain.Select.Bank.Response

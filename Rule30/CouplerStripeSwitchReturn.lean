import Rule30.CouplerStripeSwitchCycle

/-! The two periodic inputs of the addressed memory force a full
seven-tick return everywhere to its west. An enabled update is
therefore the very first failure of the return. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

def Quiet (x : Row) (k : Int) (s : Nat) :=
  ∀t,s≤t → ray x (t+7) k=ray x t k

variable {x : Row} {k l : Int} {s b t : Nat}

theorem Wave.quiet (h : Wave x k s b) : Quiet x k s := by
  intro t v
  rw [h (t+7) (by omega),h t v,later]

theorem Quiet.back (a : Quiet x (k-1) s) (v : Quiet x k s) :
    Quiet x (k-2) s := by
  intro t y
  have r := v (t+1) (by omega)
  rw [show t+1+7=t+7+1 by omega,Carrier.advance,Carrier.advance x t,a t y,v t y,
    localRule,localRule,Bool.xor_left_inj] at r
  exact r

theorem First.before (h : First x k l s b) (t : Nat) (v : s≤t) :
    Agree (l-1) (ray x (t+7)) (ray x t) := by
  have r (n : Nat) : Quiet x (l-1-↑n-1) s ∧ Quiet x (l-1-↑n) s := by
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero,show l-1-1=l-2 by omega]
      exact ⟨h.source.quiet,h.low.quiet⟩
    | succ n ih =>
      rw [show l-1-↑(n+1:Nat)-1=l-1-↑n-2 by omega,
        show l-1-↑(n+1:Nat)=l-1-↑n-1 by omega]
      exact ⟨ih.1.back ih.2,ih.1⟩
  intro j l'
  have e := (r (l-1-j).toNat).2 t v
  rwa [show l-1-↑(l-1-j).toNat=j by omega] at e

def Break (x : Row) (k : Int) (t : Nat) :=
  Agree (k-1) (ray x (t+7)) (ray x t) ∧ ray x (t+7) k≠ray x t k

theorem selected {m : Input} (h : m.Ready x) (l : 1900≤t) :
    Break x m.output t ↔ m.answer=true :=
  ⟨fun v => (resultAt h l).mp v.2,fun v =>
    ⟨(addressed h).before t l,(resultAt h l).mpr v⟩⟩

theorem off {m : Input} (h : m.Ready x) (l : 1900≤t) (e : m.answer=false) :
    Agree m.output (ray x (t+7)) (ray x t) := by
  intro i q
  by_cases z : i=m.output
  · rw [z,update h l,e,Bool.xor_false]
  exact (addressed h).before t l _ (by omega)

theorem Break.unique {j : Int} (h : Break x k t) (g : Break x j t) : k=j := by
  rcases Int.lt_trichotomy k j with p|p|p
  · exact False.elim (h.2 (g.1 _ (by omega)))
  · exact p
  exact False.elim (g.2 (h.1 _ (by omega)))

end Rule30.WriteChain.Switch

import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowPort

/-! Repeated division at observed return points on a single orbit. The observation relation uses only the original field, divisor and preceding reports. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {d n t w i : Nat} {y : Row}

theorem resumed (y : Row) (t w u : Nat) (x : Int) :
    Rule30.run (view y t w) u x=Rule30.run y (t+u) (x+↑t-↑w) := by
  induction u generalizing x with
  | zero => rfl
  | succ u ih =>
    rw [Rule30.run,Rule30.step,ih,ih,ih,←Nat.add_assoc,Rule30.run,Rule30.step,
      show x-1+↑t-↑w=x+↑t-↑w-1 by omega,show x+1+↑t-↑w=x+↑t-↑w+1 by omega]

theorem combine (y : Row) (t w u v : Nat) : view (view y t w) u v=view y (t+u) (w+v) := by
  funext x
  rw [view,resumed,view]
  congr 1;omega

inductive Visit (y : Row) (d : Nat) : Nat → Nat → Nat → Prop
  | initial : Visit y d 0 0 0
  | next {m t w r z : Nat} : Visit y d m t w → report (view y t w) d r z →
      Visit y d (m+1) (t+restart d r z) (w+displacement d r z)

theorem startView (y : Row) : view y 0 0=y := by
  funext x
  simp [view,Rule30.run]

theorem forward (d r z : Nat) : 0<restart d r z := by
  unfold restart extra
  omega

theorem repeatLaw (h : 0<d) (v : admits y d i) (a : Visit y d n t w) :
    n≤t ∧ admits (view y t w) d (i/d^n) := by
  induction a with
  | initial => rw [startView,Nat.pow_zero,Nat.div_one];exact ⟨Nat.le_refl _,v⟩
  | @next m t w r z l e ih =>
    have g := forward d r z
    refine ⟨by omega,?_⟩
    rw [←combine,Nat.pow_succ,←Nat.div_div_eq_div_mul]
    exact again h ih.2 e

theorem existsVisit (h : 0<d) (v : admits y d i) (n : Nat) :
    ∃t w,Visit y d n t w := by
  induction n with
  | zero => exact ⟨0,0,.initial⟩
  | succ n ih =>
    obtain ⟨t,w,a⟩ := ih
    exact ⟨_,_,a.next (admitReport h (repeatLaw h v a).2)⟩

theorem deterministic {u v : Nat} (a : Visit y d n t w) (g : Visit y d n u v) :
    t=u ∧ w=v := by
  induction a generalizing u v with
  | initial => cases g;exact ⟨rfl,rfl⟩
  | next l e ih =>
    cases g with
    | next m s =>
      obtain ⟨rfl,rfl⟩ := ih m
      obtain ⟨rfl,rfl⟩ := agrees e s
      exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow

import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagRun

/-!
Fixed-dimensional slots on the periodic western extension. A single
large reset in each slot sets both the front credit and the rear
value at the middle. Every slot has the same two physical dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

abbrev Bank := Nat → Nat
def start (G k : Nat) := (G+G)*k
def punch (G M : Nat) (g : Bank) : Flow.Program := fun r =>
  if r%(G+G)=g (r/(G+G)%M) then G else 0

def fuel (u : Flow.Program) : Nat → Nat
  | 0 => 0
  | r+1 => fuel u r+u r

theorem motion (u : Flow.Program) (r : Nat) :
    Flow.elapsed u r=14850*r+1140*fuel u r ∧ Flow.distance u r=21796*r+1687*fuel u r := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [Flow.elapsed,Flow.distance,ih.1,ih.2,fuel,Flow.rate,Flow.size,span]
    constructor <;> omega

def left (G w a : Nat) := if a≤w then 0 else w+G+1-a
def paid (G w a : Nat) := if a≤w then a else if a≤w+G then w+1 else a-G
def cost (G w a : Nat) := if a≤w then 0 else G

variable {G M k w a : Nat} {g : Bank}

theorem card (v : g (k%M)=w) (z : a<G+G) :
    punch G M g (start G k+a)=if a=w then G else 0 := by
  rw [punch,start,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt z,
    Nat.add_comm ((G+G)*k),Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega),Nat.zero_add,v]

def aligned (G M : Nat) (g : Bank) (k : Nat) :=
  let u := punch G M g
  let r := start G k
  Flow.state u 0 r=0 ∧ Flow.earned u 0 r=G*k ∧ fuel u r=G*k

theorem part (v : g (k%M)=w) (h : aligned G M g k) (a : Nat) (z : a≤G+G) :
    let u := punch G M g
    let r := start G k+a
    Flow.state u 0 r=left G w a ∧ Flow.earned u 0 r=G*k+paid G w a ∧ fuel u r=G*k+cost G w a := by
  induction a with
  | zero => simpa [left,paid,cost,aligned] using h
  | succ a ih =>
    obtain ⟨x,y,t⟩ := ih (by omega)
    dsimp only
    rw [←Nat.add_assoc,Flow.state,Flow.earned,fuel,x,y,t,card v (by omega)]
    rcases Nat.lt_trichotomy a w with e|e|e
    · simp [Divide.reload,credit,left,paid,cost,Nat.le_of_lt e,Nat.succ_le_of_lt e,Nat.ne_of_lt e,Nat.add_assoc]
    · subst a
      simp [Divide.reload,credit,left,paid,cost,show ¬w+1≤w by omega,show w+1≤w+G by omega]
      omega
    have e₁ : ¬a≤w := by omega
    have e₂ : ¬a+1≤w := by omega
    by_cases b : a≤w+G
    · have j : w+G+1-a≠0 := by omega
      simp [Divide.reload,credit,left,paid,cost,e₁,e₂,Nat.ne_of_gt e,b,j,beq_eq_false_iff_ne.mpr j]
      split <;> omega
    simp [Divide.reload,credit,left,paid,cost,e₁,e₂,Nat.ne_of_gt e,b,show ¬a+1≤w+G by omega,
      show w+G+1-a=0 by omega]
    omega

theorem every (h : ∀s<M,g s<G) (p : 0<M) (k : Nat) : aligned G M g k := by
  induction k with
  | zero => simp [aligned,start,Flow.state,Flow.earned,fuel]
  | succ k ih =>
    have z := h _ (Nat.mod_lt k p)
    have t := part (w:=g (k%M)) rfl ih (G+G) (Nat.le_refl _)
    rw [aligned,start,Nat.mul_succ,Nat.mul_succ]
    have e : ¬G+G≤g (k%M)+G := by omega
    simpa [left,paid,cost,start,e,show ¬G+G≤g (k%M) by omega,
      show g (k%M)+G+1-(G+G)=0 by omega] using t

theorem middle (h : ∀s<M,g s<G) (p : 0<M) (k : Nat) :
    let u := punch G M g
    let r := start G k+G
    let w := g (k%M)
    Flow.state u 0 r=w+1 ∧ Flow.earned u 0 r=G*k+(w+1) ∧ fuel u r=G*k+G := by
  have z := h _ (Nat.mod_lt k p)
  have v := part (w:=g (k%M)) rfl (every h p k) G (by omega)
  simpa [left,paid,cost,Nat.not_le_of_gt z,show g (k%M)+G+1-G=g (k%M)+1 by omega] using v

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

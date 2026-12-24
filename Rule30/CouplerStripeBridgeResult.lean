import Rule30.CouplerStripeBridgeFront

/-! At arbitrarily late crossings, every earlier strand result
can affect the old target and the next write, even at a prescribed
current pin value. A separate comparison changes the incoming
digit alone at the gate and flips both writes without changing
the earlier gate results or the arithmetic repair dates. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem grows (k : Nat) : k<tick k := by
  induction k with
  | zero => rw [starts.1];decide
  | succ k ih => exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (order (Nat.lt_succ_self k))

theorem postRepair {n k : Nat} (a b : Nat) (l : k<width n) (u : 3≤k) :
    let r := octet (a+b)
    let y := field n a b
    let z := field n (a+2^k) b
    octet (a+2^k+b)=r ∧ Return y 0 (finish r) ∧ Return z 0 (finish r) ∧
      finish r<tick k ∧ Response z y k := by
  have p : 8∣2^k := by
    rw [show (8:Nat)=2^3 by decide]
    exact Nat.pow_dvd_pow 2 u
  obtain ⟨v,g⟩ := p
  have e : octet (a+2^k+b)=octet (a+b) := by
    apply Fin.ext
    dsimp [octet]
    omega
  have r := (Forge.atContact (Forge.fromRegister n a b).1).restore
  have s := (Forge.atContact (Forge.fromRegister n (a+2^k) b).1).restore
  rw [e] at s
  exact ⟨e,r,s,later u _,respond a b l⟩

theorem arbitrary (b horizon : Nat) :
    ∃n k,k<width n ∧ 3≤k ∧ horizon<tick k ∧
      (∀a, let x := Forge.prepared n a b
           let y := field n a b
           Forge.Ongoing x ∧ Uses y ∧ finish (octet (a+b))<tick k ∧
             Response (field n (a+2^k) b) y k) ∧
      (∀i<k,∀c : Bool,∃a d : Nat,∃p q : List Bool,
        let y := field n a b
        let z := field n d b
        a<2^(k+1) ∧ d<2^(k+1) ∧ p.length=i ∧ p.length+1+q.length=k ∧
        record y k=p++false::q ∧ record z k=p++true::q ∧
        pin y k=c ∧ pin z k=c ∧ before y k≠before z k ∧ result y k≠result z k) := by
  let k := horizon+3
  have u : 3≤k := by dsimp [k];omega
  have l : k<width k := by unfold width;omega
  refine ⟨k,k,l,u,by have := grows k;dsimp [k] at *;omega,?_,
    fun i p c => depends b l p c⟩
  intro a
  have g := circuit k a b
  exact ⟨g.2.1,g.2.2.1,later u _,respond a b l⟩

end Rule30.WriteChain.Bridge

import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankPulse

/-!
No positive cycle of pulses can restore this seed. Rewinding a restored gate would require an earlier western defect.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Coupler.Stripe (Gate)

theorem marked {y : Row} {t : Nat} (g : t%2=0) (h : layer y t=seed) :
    Gate (Rule30.run y t) WriteChain.Strip.stripe (site t 131) := by
  have q : site t 131%2=1 := by unfold site;omega
  refine ⟨WriteChain.Strip.alternating,?_,?_,?_⟩
  · rw [WriteChain.Strip.stripe,q]
    rfl
  · intro z v
    let i := ((↑t:Int)-908-z).toNat
    have l : 132≤i := by unfold i;unfold site at v;omega
    have e : z=site t i := by unfold i site;omega
    rw [e]
    change layer y t i=_
    rw [h,paddedSeed _ l,Parity.stripe,WriteChain.Strip.stripe]
    apply decide_eq_decide.mpr
    unfold site
    simp
    omega
  let f (j : Nat) := seed (131-j)
  have m : ∀i : Nat,i<10 → Rule30.run y t (site t 131+↑i)=f (0+i) := by
    intro i l
    rw [show site t 131+↑i=site t (131-i) by unfold site;omega,Nat.zero_add]
    exact congrFun h _
  rw [value m]
  exact Or.inl (by decide +kernel)

theorem blocked {r : Nat} (l : 0<r) (e : r%2=0) : cycle r≠seed := by
  intro k
  obtain ⟨y,a,v⟩ := extendsTo r
  have u := marked (by unfold start;omega) a
  rw [k] at v
  have h := marked (by unfold start;omega) v
  rw [show start r=start 0+15*r by unfold start;omega,Rule30.run_add] at h
  have p := (Coupler.Stripe.rewind h).first
  exact p.2 (u.first.1 _ (by unfold site;omega))

theorem changes {r : Nat} (h : 0<r) :
    ∃q : Nat,q≤132+30*r ∧ cycle r q≠seed q := by
  let b := 132+30*r
  by_cases v : r%2=0
  · apply Decidable.byContradiction
    intro g
    apply blocked h v
    funext q
    by_cases f : q≤b
    · apply Decidable.byContradiction
      exact fun z => g ⟨q,f,z⟩
    rw [outsideSeed r q (by unfold b at f;omega),paddedSeed q (by unfold b at f;omega),
      odd,v]
    rfl
  refine ⟨b,Nat.le_refl _,?_⟩
  rw [outsideSeed r b (Nat.le_refl _),paddedSeed b (by unfold b;omega),
    show odd r=true by unfold odd;exact decide_eq_true (by omega),
    show Parity.stripe true b=(!Parity.stripe false b) from switches false b]
  cases Parity.stripe false b <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank

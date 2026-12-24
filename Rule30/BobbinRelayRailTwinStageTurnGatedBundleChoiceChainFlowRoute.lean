import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRelay

/-! Whole-row invariant at every pair of trips. Contact coordinates are external. A halted entry can be read repeatedly using identity returns. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

theorem joined (y : Row) (p q : Point) :
    move (move y p) q=move y (Paths.join p q) := combine ..

variable {M : Machine} {i n : Nat} {y : Row} {p q : Point}

theorem one (g : admits y M.d i) : ∃p,cycle y M p := by
  obtain ⟨z,p,e⟩ := fetchAny M.pos g
  obtain ⟨q,v⟩ := executeAny g e
  exact ⟨_,z,p,q,e,v,rfl⟩

theorem update (g : admits y M.d i) (e : cycle y M p) :
    0<p.1 ∧ admits (move y p) M.d (M.next i) := by
  obtain ⟨z,u,v,f,w,rfl⟩ := e
  have k := executed g f w
  rw [←joined]
  exact ⟨by dsimp only [Paths.join];have := k.1;omega,k.2⟩

theorem single (g : admits y M.d i) (e : cycle y M p) (v : cycle y M q) : p=q := by
  obtain ⟨z,u,l,w,k,rfl⟩ := e
  obtain ⟨a,b,c,f,h,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := (visits M.pos g).mp w
  obtain ⟨rfl,rfl⟩ := (visits M.pos g).mp f
  have m := (fetchLaw M.pos g w).2.2.2
  rw [((visits M.pos m).mp k).2,((visits M.pos m).mp h).2]

inductive Reached : Row → Machine → Nat → Point → Prop
  | first {y M} : Reached y M 0 (0,0)
  | step {y M n p q} : cycle y M p → Reached (move y p) M n q →
      Reached y M (n+1) (Paths.join p q)

theorem arrive (g : admits y M.d i) (n : Nat) : ∃p,Reached y M n p := by
  induction n generalizing y i with
  | zero => exact ⟨_,.first⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := one g
    obtain ⟨q,t⟩ := ih (update g h).2
    exact ⟨_,.step h t⟩

theorem law (g : admits y M.d i) (e : Reached y M n p) :
    n≤p.1 ∧ admits (move y p) M.d (iterateSource M.next i n) := by
  induction e generalizing i with
  | first =>
    change 0≤0 ∧ admits (view _ 0 0) _ i
    rw [startView]
    exact ⟨Nat.le_refl 0,g⟩
  | step v _ ih =>
    have u := update g v
    obtain ⟨r,a⟩ := ih u.2
    rw [←joined]
    exact ⟨by dsimp only [Paths.join];have := u.1;omega,a⟩

theorem unique (g : admits y M.d i) (e : Reached y M n p) (v : Reached y M n q) : p=q := by
  induction e generalizing i q with
  | first => cases v;rfl
  | step u c ih =>
    cases v with
    | step w l =>
      obtain rfl := single g u w
      rw [ih (update g u).2 l]

theorem count (g : admits y M.d i) (e : Reached y M n p) :
    let u := iterateSource M.next i n
    ∀k≤u,Rule30.run y (p.1+15*k) (↑(p.1+15*k:Nat)+408-↑p.2)=(k != u) := by
  intro u k l
  have v := visible (law g e).2 k l
  rw [move,resumed] at v
  rw [←v];congr 1 <;> omega

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow

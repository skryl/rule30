import Rule30.CouplerStripeSelectBankVoteEastRouteEarlier

/-! Earlier first choices are stable under arbitrary
changes at and beyond the current payload. The statement includes
every previous candidate rejection implicit in those choices. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j n i : Nat} {p q : Point}

def History (x y : Row) (j i : Nat) :=
  ∀n : Nat,n≤i → ∀p,At x j n p ↔ At y j n p

theorem stableNext (h : Seed x j) (g : Bridge.Ready x p) (v : Next x j p q)
    (u : Shared (Depth.slot q.slot+1) y x) : Next y j p q :=
  ⟨unchanged v.toPass u,fun _ b => notEarlier h g v (fun i l => u i (by omega)) b⟩

theorem stable (h : Seed x j) (a : At x j i p) (u : Shared (Depth.slot p.slot+1) y x) :
    At y j i p := by
  induction a with
  | start a f => exact .start (keep a u) (scale (east a u) f)
  | step a v ih =>
    exact .step (ih (preceding v.grows u)) (stableNext h (ready a) v u)

theorem past (a : At x j i p) (l : n≤i) :
    ∃q,At x j n q ∧ q.slot+(i-n)≤p.slot := by
  induction a with
  | @start p a f =>
    have e : n=0 := by omega
    subst n
    exact ⟨p,.start a f,Nat.le_refl _⟩
  | @step i p q a v ih =>
    by_cases e : n=i+1
    · subst n
      exact ⟨q,.step a v,by omega⟩
    obtain ⟨r,u,g⟩ := ih (by omega)
    have := v.grows
    exact ⟨r,u,by omega⟩

theorem history (h : Seed x j) (a : At x j i p) (u : Shared (Depth.slot p.slot+1) y x) :
    History x y j i := by
  intro n l q
  obtain ⟨r,b,z⟩ := past a l
  have v := stable h b (y:=y) (fun i e => u i (by unfold Depth.slot at *;omega))
  exact ⟨fun w => same w b ▸ v,fun w => same w v ▸ b⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route

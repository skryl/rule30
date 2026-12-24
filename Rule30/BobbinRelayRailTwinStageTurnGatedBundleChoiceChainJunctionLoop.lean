import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionRestart

/-!
Arbitrarily many returns, with a single exterior and no bound on the
argument or the number of elapsed ticks. The policy is external.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {G i n : Nat} {x : Row} {p q : Point} {b : Bool}
variable {s : List (Option Nat)}

inductive Visit (s : List (Option Nat)) : Row → Nat → Nat → Bool → Nat → Point → Prop
  | first {x G d b} : Visit s x G d b 0 (0,0)
  | next {x G d b k p q} : route x G d s b p →
      Visit s (Flow.Relay.move x p) G d false k q →
      Visit s x G d b (k+1) (Flow.Paths.join p q)

def mode (b : Bool) (n : Nat) := b && (n==0)

theorem allDates (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s)
    (n : Nat) : ∃p,Visit s x G M.d b n p := by
  induction n generalizing i x b with
  | zero => exact ⟨_,.first⟩
  | succ n ih =>
    obtain ⟨p,v⟩ := total h g f c
    obtain ⟨q,u⟩ := ih (returned h g f c v).2
    exact ⟨_,.next v u⟩

theorem invariant (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s)
    (w : Visit s x G M.d b n p) :
    n≤p.1 ∧ Live (Flow.Relay.move x p) M G (iterateSource M.next i n) (mode b n) := by
  induction n generalizing i x b p with
  | zero =>
    cases w
    change 0≤0 ∧ Live (Flow.view _ 0 0) _ _ i (mode b 0)
    rw [Flow.startView,mode,beq_self_eq_true,Bool.and_true]
    exact ⟨Nat.le_refl 0,f⟩
  | succ n ih =>
    cases w with
    | next v a =>
      have u := returned h g f c v
      obtain ⟨l,y⟩ := ih u.2 a
      have eq : mode b (n+1)=mode false n := by simp [mode]
      rw [←Flow.Relay.joined,eq]
      exact ⟨by dsimp only [Flow.Paths.join];have := u.1;omega,y⟩

theorem unique (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s)
    (w : Visit s x G M.d b n p) (u : Visit s x G M.d b n q) : p=q := by
  induction n generalizing i x b p q with
  | zero => cases w;cases u;rfl
  | succ n ih =>
    cases w with
    | next a e =>
      cases u with
      | next y t =>
        obtain rfl := ((result h g f c).mp a).trans ((result h g f c).mp y).symm
        rw [ih (returned h g f c a).2 e t]

def detects (s : List (Option Nat)) (x : Row) (G d : Nat) (b : Bool) :=
  ∃n p, Visit s x G d b n p ∧ alarm (Flow.Relay.move x p) G d (mode b n)

theorem equivalent (h : Room M G) (g : 2≤G) (f : Live x M G i b) (c : Balanced.cables M G s) :
    detects s x G M.d b ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨n,p,w,v⟩
    exact ⟨n,(stops h g (invariant h g f c w).2).mp v⟩
  rintro ⟨n,t⟩
  obtain ⟨p,w⟩ := allDates h g f c n
  exact ⟨n,p,w,(stops h g (invariant h g f c w).2).mpr t⟩

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

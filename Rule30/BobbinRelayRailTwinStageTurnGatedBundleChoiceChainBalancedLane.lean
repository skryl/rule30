import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedSwitch

/-!
Use separate fixed outputs for the five multipliers and stop. Each
active low is produced by its own Rule 30 collision.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2300
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point tap localStep)

variable {M : Machine} {G d a i : Nat} {x : Row} {l : Option Nat}

def linePort (M : Machine) (i : Nat) := (M.lookup i).map (fun e => e.a)

def bounded (G : Nat) (l : Option Nat) := l.getD 0<G

def wire (G : Nat) : Option Nat → Point
  | none => (15990*G+15675,23483*G+22931)
  | some a => (15990*G+14865*a+15675,23483*G+21796*a+22930)

def port (G k : Nat) (l : Option Nat) := Flow.Paths.join (gate G k) (wire G l)
def triggered (x : Row) (G k : Nat) (l : Option Nat) := tap x (port G k l)=false

theorem wiring (G i a : Nat) :
    port G i none=Charged.Dual.Collision.far (guardAt G i 0) ∧
    port G i (some a)=Charged.Dual.Collision.near (guardAt G i a) := by
  dsimp only [port,wire,Charged.Dual.Collision.near,Charged.Dual.Collision.far,guardAt,Flow.Paths.join]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem fits (h : Room M G) (i : Nat) : bounded G (linePort M i) := by
  have y := (h.2 i).1
  unfold linePort bounded
  cases e : M.lookup i with
  | none => exact positive h
  | some r =>
    rw [Charged.opcode,e] at y
    change r.a+1<G at y
    exact Nat.lt_of_succ_lt y

theorem optionData (M : Machine) (i : Nat) :
    linePort M i=none ↔ M.done i := by
  rw [linePort,Machine.done]
  cases M.lookup i <;> simp

theorem coefficient (M : Machine) (i : Nat) :
    (linePort M i).getD M.d=(Charged.line M i).a := by
  unfold Charged.line linePort
  cases M.lookup i <;> rfl

/-- Each output decides *its own equality* on the original orbit.
It does not depend on examining any earlier wire. -/
theorem selected (h : Room M G) (f : Active x M G i) (v : bounded G l) :
    triggered x G i l ↔ l=linePort M i := by
  unfold triggered
  cases l with
  | none =>
    rw [(wiring G i 0).1,(outputs h f (positive h)).2,decide_eq_false_iff_not]
    unfold linePort Charged.opcode
    cases M.lookup i <;> simp
  | some a =>
    change a<G at v
    rw [(wiring G i a).2,(outputs h f v).1,bne_eq_false_iff_eq]
    unfold linePort Charged.opcode
    cases M.lookup i with
    | none => simp
    | some z =>
      change z.a+1=a+1 ↔ some a=some z.a
      rw [Option.some.injEq];omega

theorem emits (h : Room M G) (f : Active x M G i) :
    triggered x G i (linePort M i) := (selected h f (fits h i)).mpr rfl

theorem haltPort (h : Room M G) (f : Active x M G i) :
    triggered x G i none ↔ M.done i := by
  rw [selected h f (show bounded G none from positive h),eq_comm,optionData]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

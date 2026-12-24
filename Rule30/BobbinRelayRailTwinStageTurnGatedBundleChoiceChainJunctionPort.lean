import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionSlot

/-!
Each tested outlet is a single physical value on the unmodified orbit.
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

open Tag.Return.Needle (stamp)
open Charged.Dual.Collision (near far pairAt)

variable {M : Machine} {x : Row} {G A i s v w a : Nat} {l : Option Nat}

def encode : Nat → Option Nat
  | 0 => none
  | a+1 => some a

def outlet (G s v : Nat) (l : Option Nat) :=
  Flow.Paths.join (stamp G s v) (Balanced.wire G l)

theorem injective {w b : Nat} : encode w=encode b ↔ w=b := by
  cases w <;> cases b <;> simp [encode]

theorem fits (l : w<G) : bounded G (encode w) := by
  cases w <;> simp [bounded,encode] <;> omega

theorem wiring (G A i s v a : Nat) :
    Flow.Paths.join (mark G A i) (outlet G s v none)=far (guardAt G A i s v 0) ∧
    Flow.Paths.join (mark G A i) (outlet G s v (some a))=near (guardAt G A i s v a) := by
  dsimp only [outlet,Balanced.wire,near,Charged.Dual.Collision.far,guardAt,Flow.Paths.join]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem guardBits (p : Runs x M G A i) (d : Direct M G i s v w) (r : a<G) :
    tap x (near (guardAt G A i s v a))=(w != a+1) ∧
    tap x (far (guardAt G A i s v a))=decide (a<w) := by
  obtain ⟨f,n,B,y,j,u,b,rfl,t⟩ := p
  have c := counts t d r
  have e := Balanced.discriminator 0 (A*i+v) w a
  simp only [Balanced.sampleDate,Balanced.pace,show scale 0=0 from rfl,
    Nat.zero_add,Nat.one_mul,Nat.zero_mul] at e
  have z := (pairAt (k:=date A i v a) b u (sample G i s a)
    (by rw [c.1,c.2.1];exact e.1)).2
  rw [date,c.1,c.2.1,e.2.1,e.2.2] at z
  rw [position t d r]
  exact z

theorem output (p : Runs x M G A i) (d : Direct M G i s v w) (r : bounded G l) :
    tap x (Flow.Paths.join (mark G A i) (outlet G s v l))=false ↔ l=encode w := by
  cases l with
  | none =>
    rw [(wiring G A i s v 0).1,(guardBits p d (show 0<G from Nat.zero_lt_of_lt d.2.2)).2,
      decide_eq_false_iff_not]
    cases w <;> simp [encode]
  | some a =>
    change a<G at r
    rw [(wiring G A i s v a).2,(guardBits p d r).1,bne_eq_false_iff_eq]
    cases w <;> simp [encode] <;> omega

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice

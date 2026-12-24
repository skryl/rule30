import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankMachine

/-!
A differing control opens a write when its other input is low. If the targets differ beforehand, they necessarily agree afterward.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Field := Nat → Tape

/-- Rays 0 and 1 feed target 2. Rays 1 and 2 feed target 3. -/
def Regular (x : Field) :=
  ∀r i,x (r+1) (i+2)=(x r (i+2) ^^ (x r (i+1) || x r i))

def Hit (x y : Field) (r i : Nat) :=
  x r i=y r i ∧ x (r+1) i≠y (r+1) i

def Quiet (x y : Field) (i : Nat) := ∀r≤4,¬Hit x y r i

variable {x y : Field} {r i : Nat}

theorem both {a b u v : Bool} (h : a≠b) (z : u=v → (u ^^ a)=(v ^^ b)) :
    (u ^^ a)=(v ^^ b) := by
  cases a <;> cases b <;> cases u <;> cases v <;> simp at h z ⊢

theorem high {a b e f u v : Bool} (h : a≠b) (e1 : u=v)
    (e2 : (u ^^ (a || e))=(v ^^ (b || f))) : (u ^^ (a || e))=(!u) := by
  subst v
  cases a <;> cases b <;> cases e <;> cases f <;> cases u <;> simp at h e2 ⊢

theorem hold (h : Quiet x y i) (l : r≤4) (p : x r i=y r i) :
    x (r+1) i=y (r+1) i :=
  Decidable.byContradiction (fun g => h r l ⟨p,g⟩)

theorem together (a : Regular x) (b : Regular y)
    (h : Quiet x y (i+2)) (l : r≤4)
    (p : x r (i+1)≠y r (i+1)) (v : x r i=false) (w : y r i=false) :
    x (r+1) (i+2)=y (r+1) (i+2) := by
  have g := hold h l
  rw [a,b,v,w,Bool.or_false,Bool.or_false] at g ⊢
  exact both p g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast

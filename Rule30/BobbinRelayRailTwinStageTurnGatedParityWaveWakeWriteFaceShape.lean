import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFace

/-!
Four table entries of odd parity are an AND with fixed input and output polarities.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def slot (f r : Nat → Nat) (k : Nat) (a b : Bool) :=
  let j := if b then r k else k
  if a then f j else j

theorem shape (g : Bool → Bool → Bool)
    (h : (g false false ^^ g true false)≠(g false true ^^ g true true)) :
    ∃p q c : Bool,∀a b : Bool,g (a ^^ p) (b ^^ q)=(c ^^ (a && b)) := by
  let y := fun u v w z a b : Bool => if b then (if a then z else w) else (if a then v else u)
  have a : ∀u v w z : Bool,(u ^^ v)≠(w ^^ z) →
      ∃p q c : Bool,∀a b : Bool,y u v w z (a ^^ p) (b ^^ q)=(c ^^ (a && b)) := by
    unfold y
    decide +kernel
  let w := y (g false false) (g true false) (g false true) (g true true)
  have e : g=w := by
    funext i j
    cases i <;> cases j <;> rfl
  rw [e]
  exact a _ _ _ _ h

variable {n : Nat} {f r : Nat → Nat} {k : Nat}

theorem fits (h : Paired f n) (u : Paired r n) (l : k<n) (a b : Bool) :
    slot f r k a b<n := by
  have e (b : Bool) : (if b then r k else k)<n := by
    split
    · exact (u k l).1
    exact l
  unfold slot
  cases a
  · exact e b
  exact (h _ (e b)).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face

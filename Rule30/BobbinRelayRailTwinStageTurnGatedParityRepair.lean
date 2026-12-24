import Rule30.BobbinRelayRailTwinStageTurnGatedParitySeal

/-!
At an even site a the missing high receives the carry from its right.
Ordinary Rule 30 duplicates that bit and then writes its complement at a.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {y : Row} {a : Int} {s : Bool}

def Calm (y : Row) (a : Int) := ∀ z<a, y z=decide (z%2=0)
def Junction (y : Row) (a : Int) (s : Bool) :=
  Calm y a ∧ y a=false ∧ y (a+1)=s ∧ y (a+2)=false

theorem quiet (c : Calm y a) : Calm (Rule30.step y) (a-1) := by
  intro z l
  rw [Rule30.step,c _ (by omega),c _ (by omega),c _ (by omega)]
  rcases (show z%2=0 ∨ z%2=1 by omega) with e|e
  · rw [e,show (z-1)%2=1 by omega,show (z+1)%2=1 by omega]
    rfl
  rw [e,show (z-1)%2=0 by omega,show (z+1)%2=0 by omega]
  rfl

def Fork (y : Row) (a : Int) (s : Bool) :=
  Calm y (a-1) ∧ y (a-1)=true ∧ y a=s ∧ y (a+1)=s

theorem fork (e : a%2=0) (h : Junction y a s) : Fork (Rule30.step y) a s := by
  obtain ⟨c,h0,h1,h2⟩ := h
  have r : y (a-1)=false := by rw [c _ (by omega),show (a-1)%2=1 by omega];rfl
  refine ⟨quiet c,?_,?_,?_⟩
  · rw [Rule30.step,c _ (by omega),show (a-1-1)%2=0 by omega,r,
      show a-1+1=a by omega,h0]
    rfl
  · rw [Rule30.step,r,h0,h1]
    cases s <;> rfl
  rw [Rule30.step,show a+1-1=a by omega,h0,h1,show a+1+1=a+2 by omega,h2]
  cases s <;> rfl

theorem heal (e : a%2=0) (h : Fork y a s) : Calm (Rule30.step y) a ∧ Rule30.step y a=(!s) := by
  obtain ⟨c,h0,h1,h2⟩ := h
  have r : y (a-1-1)=true := by rw [c _ (by omega),show (a-1-1)%2=0 by omega];rfl
  constructor
  · intro z l
    by_cases v : z<a-1-1
    · exact quiet c z v
    rcases (show z=a-1 ∨ z=a-1-1 by omega) with rfl|rfl
    · rw [Rule30.step,r,h0,show a-1+1=a by omega,h1,show (a-1)%2=1 by omega]
      cases s <;> rfl
    rw [Rule30.step,c _ (by omega),show (a-1-1-1)%2=1 by omega,r,
      show a-1-1+1=a-1 by omega,h0,show (a-1-1)%2=0 by omega]
    rfl
  rw [Rule30.step,h0,h1,h2]
  cases s <;> rfl

theorem repair (e : a%2=0) (h : Junction y a s) :
    Fork (Rule30.step y) a s ∧ Calm (Rule30.step (Rule30.step y)) a ∧ Rule30.step (Rule30.step y) a=(!s) ∧
    (Calm (Rule30.step (Rule30.step y)) (a+1) ↔ s=false) := by
  have f := fork e h
  obtain ⟨c,r⟩ := heal e f
  refine ⟨f,c,r,?_⟩
  constructor
  · intro z
    have v := z a (by omega)
    rw [e,r] at v
    cases s <;> first | rfl | contradiction
  intro g z l
  rcases (show z<a ∨ z=a by omega) with v|rfl
  · exact c z v
  rw [r,e,g];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity

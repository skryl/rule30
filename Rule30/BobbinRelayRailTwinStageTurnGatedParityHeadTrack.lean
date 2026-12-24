import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadFirst

/-!
A five-bit tracking rule for the first incomplete pair on any row with a western checkerboard.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The edge takes one of three eastward steps. Only five current bits
are needed to select it. -/
def jump (a b c d e : Bool) : Nat :=
  if a && !(b || c) then (if !d && e then 4 else 2) else 0

def move (y : Row) (z : Int) :=
  jump (y z) (y (z+1)) (y (z+2)) (y (z+3)) (y (z+4))

def follow (x : Row) (a : Int) : Nat → Int
  | 0 => a
  | t+1 => let z := follow x a t
           z + ↑(move (Rule30.run x t) z)

variable {x y : Row} {z a : Int}

theorem reach (y : Row) (z : Int) :
    move y z=0 ∨ move y z=2 ∨ move y z=4 := by
  unfold move jump
  split
  · split <;> simp
  simp

theorem steady (e : z%2=1) (k : Calm y z) : Calm (Rule30.step y) z := by
  intro i h
  by_cases u : i<z-1
  · exact Parity.quiet k i u
  rw [Rule30.step,k _ (by omega),k _ (by omega),show (i-1)%2=1 by omega,show i%2=0 by omega]
  rfl

theorem addPair (e : z%2=1) (k : Calm y z) (h : y z=false) (g : y (z+1)=true) :
    Calm y (z+2) := by
  intro i m
  rcases (show i<z ∨ i=z ∨ i=z+1 by omega) with l|l|l
  · exact k _ l
  · rw [l,h,e];rfl
  rw [l,g,show (z+1)%2=0 by omega];rfl

theorem progress (h : Edge y z) : Edge (Rule30.step y) (z+↑(move y z)) := by
  obtain ⟨e,k,g⟩ := h
  have r := steady e k
  have u := k (z-1) (by omega)
  rw [show (z-1)%2=0 by omega] at u
  change y (z-1)=true at u
  by_cases m : y z && !(y (z+1) || y (z+2))
  · simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at m
    obtain ⟨v,b,c⟩ := m
    have j : Rule30.step y z=false := by rw [Rule30.step,u,v];rfl
    have i : Rule30.step y (z+1)=true := by
      rw [Rule30.step,show z+1-1=z by omega,show z+1+1=z+2 by omega,v,b,c];rfl
    have q := addPair e r j i
    have f : Rule30.step y (z+2)=y (z+3) := by
      rw [Rule30.step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,b,c]
      cases y (z+3) <;> rfl
    have w : Rule30.step y (z+2+1)=(y (z+3) || y (z+4)) := by
      rw [Rule30.step,show z+2+1-1=z+2 by omega,show z+2+1+1=z+4 by omega,
        show z+2+1=z+3 by omega,c]
      cases y (z+3) <;> cases y (z+4) <;> rfl
    by_cases t : y (z+3)=false ∧ y (z+4)=true
    · have a := addPair (by omega : (z+2)%2=1) q (f.trans t.1) (by rw [w,t.2];simp)
      rw [show z+2+2=z+4 by omega] at a
      rw [show move y z=4 by rw [move,jump,v,b,c,t.1,t.2];rfl]
      change Edge _ (z+4)
      refine ⟨by omega,a,?_⟩
      rw [Rule30.step,show z+4-1=z+3 by omega,t.1,t.2]
      simp [localRule]
    have s : move y z=2 := by
      rw [move,jump,v,b,c]
      cases p : y (z+3) <;> cases x : y (z+4) <;> simp [p,x] at t ⊢
    rw [s]
    change Edge _ (z+2)
    refine ⟨by omega,q,?_⟩
    rw [f,w]
    cases p : y (z+3) <;> cases x : y (z+4) <;> simp [p,x] at t ⊢
  have s : move y z=0 := by rw [move,jump,if_neg m]
  rw [s,Int.natCast_zero,Int.add_zero]
  refine ⟨e,r,?_⟩
  rw [Rule30.step,Rule30.step,show z+1-1=z by omega,show z+1+1=z+2 by omega,u]
  cases p : y z <;> cases v : y (z+1) <;> cases b : y (z+2) <;>
    simp [p,v,b,localRule] at m g ⊢

theorem tracks (h : Edge x a) (t : Nat) :
    Edge (Rule30.run x t) (follow x a t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact progress ih

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head

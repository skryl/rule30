import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeTransfer

/-!
A signed counter and a second data-dependent operation. In the
accumulating mode the three raw bits add three modulo eight.
In the other mode the output is the equality test on the current
two-bit count. The source bit selects the operation once.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 5600
set_option maxHeartbeats 2300000

def selector (x : Row) (s : Nat) := ray x s 79
def lo (x : Row) (s : Nat) := ray x s 23
def hi (x : Row) (s : Nat) := ray x s 211
def stored (x : Row) (s : Nat) := ray x s 1720
def pair (x : Row) (s : Nat) := (lo x s).toNat+2*(hi x s).toNat
def triple (x : Row) (s : Nat) := pair x s+4*(stored x s).toNat
def visit (s k : Nat) := s+4008+3*k

variable {x : Row} {s t : Nat} {b u q : Bool}

theorem At.cycle (h : At x t b u q) (k : Nat) : At x (t+12*k) b u q := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := ih.next.next.next.next
    have e : ∀b u q,change b (change b (change b (change b u q) (!q)) q) (!q)=u := by
      decide +kernel
    rw [Bool.not_not,Bool.not_not,e,show t+12*k+3+3+3+3=t+12*(k+1) by omega] at a
    exact a

theorem At.physical (h : At x t b u q) :
    let s := t+4008
    selector x s=b ∧ lo x s=q ∧ hi x s=u ∧
    (b=true → stored x s=(q == u)) ∧
    (b=false → stored x (s+3)=(stored x s ^^ (q || u))) := by
  have g := h.cycle 334
  exact ⟨g.read.2.1,g.read.1,h.response⟩

theorem At.transition (h : At x t b u q) :
    let s := t+4008
    selector x s=b ∧ lo x s=q ∧ hi x s=u ∧
    lo x (s+3)=(!q) ∧ hi x (s+3)=change b u q ∧
    pair x (s+3)=(pair x s+(if b then 1 else 3))%4 ∧
    (b=true → stored x s=(q == u)) ∧
    (b=false → stored x (s+3)=(stored x s ^^ (q || u)) ∧
      triple x (s+3)=(triple x s+3)%8) := by
  obtain ⟨a,c,d,z,l⟩ := h.physical
  have y := h.next.physical
  dsimp only at y
  rw [show t+3+4008=t+4008+3 by omega] at y
  refine ⟨a,c,d,y.2.1,y.2.2.1,?_,z,?_⟩
  · rw [pair,pair,y.2.1,y.2.2.1,c,d]
    cases b <;> cases q <;> cases u <;> decide
  intro f
  refine ⟨l f,?_⟩
  rw [triple,triple,pair,pair,l f,c,d,y.2.1,y.2.2.1,f]
  cases q <;> cases u <;> cases stored x (t+4008) <;> decide

theorem At.continues (h : At x t b u q) (k : Nat) :
    let s := Three.visit t k
    selector x s=b ∧
    pair x (s+3)=(pair x s+(if b then 1 else 3))%4 ∧
    (b=true → stored x s=(lo x s == hi x s)) ∧
    (b=false → stored x (s+3)=(stored x s ^^ (lo x s || hi x s)) ∧
      triple x (s+3)=(triple x s+3)%8) := by
  obtain ⟨r,j,e⟩ := h.visit k
  obtain ⟨v,f,g,_,_,a,c,d⟩ := e.transition
  dsimp only [Three.visit]
  rw [show t+4008+3*k=t+3*k+4008 by omega,f,g]
  exact ⟨v,a,c,d⟩

theorem At.total (h : At x t b u q) (k : Nat) :
    pair x (Three.visit t k)=(q.toNat+2*u.toNat+(if b then 1 else 3)*k)%4 := by
  induction k with
  | zero =>
    rw [show Three.visit t 0=t+4008 by rfl,pair,h.physical.2.1,h.physical.2.2.1]
    cases b <;> cases q <;> cases u <;> decide
  | succ k ih =>
    rw [show Three.visit t (k+1)=Three.visit t k+3 by unfold Three.visit;omega,
      (h.continues k).2.1,ih]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three

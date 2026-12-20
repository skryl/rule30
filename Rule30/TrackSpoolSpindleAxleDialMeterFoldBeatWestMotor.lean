import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestShaft

/-!
A generated bit controls indefinitely many physical counter updates.
On the low branch the pair (44,132) counts down every four ticks.
On the high branch those very same sites of the moving register
stay at (0,1). Nothing is assumed about the eastern continuation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 5800
set_option maxHeartbeats 2800000

def poll (t k : Nat) := t+268+4*k
def primary (x : Row) (s : Nat) := ray x s 44
def secondary (x : Row) (s : Nat) := ray x s 132
def register (x : Row) (s : Nat) := (primary x s).toNat+2*(secondary x s).toNat

variable {x : Row} {t k s : Nat} {b q d : Bool}

theorem Fan.first (h : Fan x t false b) :
    ∃q d,Known (ray x (poll t 0)) (shaft b q d) := by
  have z : Known (ray x (t+12)) (8,cap b false) := by
    have p := h.wake 0
    rw [Bool.and_false] at p
    exact p
  have v := h.main.growth (by decide) z 56
  rw [formInner,show t+12+56=t+68 by omega] at v
  have a := h.main.growth (by decide) v.extend 200
  rw [formOuter,show t+68+200=poll t 0 by unfold poll;omega] at a
  exact ⟨_,_,a.extend⟩

theorem Released.turn (h : Released x t b) (k : Nat)
    (e : Known (ray x (poll t k)) (shaft b q d)) :
    Known (ray x (poll t (k+1))) (shaft b (!q) (carry b q d)) := by
  have a : poll t k=t+(268+4*k) := by unfold poll;omega
  rw [a] at e
  have p := h.growth (by omega) e 4
  rw [show t+(268+4*k)+4=poll t (k+1) by unfold poll;omega] at p
  exact p.narrow (rotate b q d)

theorem Fan.motion (h : Fan x t false b) (k : Nat) :
    ∃q d, Known (ray x (poll t k)) (shaft b q d) := by
  induction k with
  | zero => exact h.first
  | succ k ih =>
    obtain ⟨q,d,e⟩ := ih
    exact ⟨_,_,h.main.turn k e⟩

theorem Known.bits (h : Known (ray x s) (shaft b q d)) :
    primary x s=(!b && q) ∧ secondary x s=(b || d) := by
  have f : ∀b q d,117<(shaft b q d).1 ∧
      (shaft b q d).2.testBit 29=(!b && q) ∧
      (shaft b q d).2.testBit 117=(b || d) := by decide +kernel
  obtain ⟨l,v,w⟩ := f b q d
  exact ⟨(h 29 (by omega)).symm.trans v,(h 117 l).symm.trans w⟩

theorem Fan.motor (h : Fan x t false b) (k : Nat) :
    let s := poll t k
    let r := poll t (k+1)
    primary x r=(!b && !primary x s) ∧
    secondary x r=(b || (secondary x s ^^ (!primary x s))) ∧
    register x r=(if b then 2 else (register x s+3)%4) := by
  obtain ⟨q,d,p⟩ := h.motion k
  have u := h.main.turn k p
  dsimp only [register]
  rw [u.bits.1,u.bits.2,p.bits.1,p.bits.2]
  cases b <;> cases q <;> cases d <;> decide

theorem Fan.stop (h : Fan x t false true) (k : Nat) : register x (poll t k)=2 := by
  obtain ⟨q,d,p⟩ := h.motion k
  rw [register,p.bits.1,p.bits.2]
  rfl

theorem Fan.count (h : Fan x t false false) (k : Nat) :
    register x (poll t k)=(register x (poll t 0)+3*k)%4 := by
  induction k with
  | zero =>
    obtain ⟨q,d,p⟩ := h.motion 0
    rw [register,p.bits.1,p.bits.2]
    cases q <;> cases d <;> decide
  | succ k ih =>
    rw [(h.motor k).2.2,ih]
    simp only [Bool.false_eq_true,if_false]
    omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West

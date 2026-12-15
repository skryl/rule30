import Rule30.CompassBellApertureSevenSoundTap
import Rule30.CompassBellApertureSevenSoundGuard

/-!
Both the one-cell guard and the finite western window preserve the
actual four-tick Queue clock, its first move and the new marked head.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass
open Queue.Tower (trial)
open Queue.Tower.Sentry

structure Socket (m : Nat) (b : Bool) where
  x : Row
  lo : Int
  low : Canal.Lower x lo 0
  top : Queue.Fast.Top x (Canal.site (13*m)+52) (Canal.roof [b])

def window (p : Option Nat) (m : Nat) (b : Bool) : Socket m b where
  x := wire p m b
  lo := -↑(radius p)
  low := exterior p m b
  top := by
    intro i
    rw [←right p m b _ (by unfold Canal.site;omega)]
    exact Canal.installed _ _ i

def guard (n m : Nat) (b : Bool) : Socket m b where
  x := masked n m b
  lo := 0
  low := mounted n m b
  top := by
    intro i
    by_cases h : m≤n
    · rw [openGate h]
      exact Canal.installed _ _ i
    rw [masked,trial,if_neg (by unfold valve;rw [offset];unfold Canal.site;omega)]
    exact Canal.installed _ _ i

variable {m : Nat} {b : Bool}

def Socket.clock (u : Socket m b) : Queue.Fast.Clock where
  x := u.x
  d := Canal.site (13*m)+62
  P := 4
  E := Queue.launch 0 [b]
  B := fun j => Canal.witness u.lo (Canal.site (13*m)+62) (2^(j+2))
  H := Queue.Fast.Top.returns (k:=10) u.top (by cases b <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact u.low.changed _ _

theorem Socket.enabled (u : Socket m b) : u.clock.Enabled FirstMark.prog := by
  apply u.clock.calibration (k:=10) u.top rfl
  rw [FirstMark.commands,show u.clock.P=4 by rfl]
  cases b <;> decide +kernel

theorem Socket.reader (u : Socket m b) :
    FirstMark.marked [b] ↔
      ∃ t,u.clock.Report 2 (Queue.data FirstMark.prog).length 1 t 0 :=
  u.clock.observer (p:=FirstMark.goal) u.enabled rfl

theorem Socket.generated (u : Socket m true) :
    let c := u.clock
    c.Move 2 (Queue.data FirstMark.prog).length (c.row 0) 49 ∧
      c.Mark 2 1 (c.row 49) ∧ Rightmost (c.row 49) (c.row 33)
        (Canal.site (13*m)+52) ∧ run u.x 196 (site m)=false := by
  let c := u.clock
  refine ⟨(c.move u.enabled (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    (c.mark (p:=FirstMark.goal) (s:=FirstMark.source [true] 1) (n:=49)
      ⟨3,rfl,rfl⟩).mp FirstMark.made.2,?_,?_⟩
  · have e : c.tap 4=Canal.site (13*m)+52 := by
      apply c.locate u.top 4
      rw [show c.P=4 by rfl]
      decide +kernel
    change Rightmost (c.row 49) (c.row 33) _
    rw [←e]
    exact c.contrast (j:=3) (w:=[]) rfl rfl
  exact (u.top.run 196 0).trans (by decide +kernel)

theorem source (b : Bool) : FirstMark.marked [b] ↔ b=true := by
  have e := Canal.exact (13*0) [b] (by simp)
  rw [Canal.placed] at e
  exact e.symm.trans ((resolved none 0 b).trans (and_iff_left (fun _ v => by contradiction)))

end Rule30.Watched.Control.Seven.Edge.Sound

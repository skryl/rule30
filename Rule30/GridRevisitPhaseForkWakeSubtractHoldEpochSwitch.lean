import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRead
import Rule30.LampStopBorrowToggleResume

/-!
One common 36-cell strip injects the countdown decision into the
stationary hold/toggle register. Its 17 ticks of western pressure
are independent of the decision and the payload. The polarity is
a choice in the strip, with no change to the pulse source.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Switch
open LampStop.Borrow.Toggle
open LampStop.Octave.Half.Band
open HiddenFollow.Phase (eff)
open HiddenTile (Strip tick)
open HiddenTile.Restart (under)
open Ruler (frame)
set_option maxRecDepth 4300
set_option maxHeartbeats 6500000

def seed (d : Bool) := if d then 0xc1eca9f5d else 0xc1eca7b8c
def clock (d : Bool) (n : Nat) := ((if d then 0x1958d8339 else 0x196cccccc) >>> (2*n))%4
def initial (d : Bool) (y : Row) : Row := fun i =>
  if i< -40 then under (clock d) (-23) 17 y i else (seed d).testBit (i+40).toNat
def drive (s c : Bool) (n : Nat) :=
  if s then Table.clock (25+n) else eff (First.pad.advance c n)
def layer (d s c : Bool) := Layer (drive s c) 36 (seed d)

theorem checked (d s c : Bool) :
    (layer d s c 17)%2^24=(pulse true (s ^^ d) 1).bits ∧
    ∀i : Fin 17,layer d s c i.val<2^36 ∧ (layer d s c i.val)%4=clock d i.val ∧
      ∀q : Fin 4,eff q.val=drive s c i.val →
      tick (2^36*q.val+layer d s c i.val)%2^36=layer d s c (i.val+1) := by
  cases d <;> cases s <;> cases c <;> decide +kernel

variable {x y : Row} {s c d : Bool}

theorem loaded (h : ∀i,i< -4 → x i=initial d y i) :
    Strip x (-40) 36 (seed d) := by
  intro i l
  rw [h _ (by omega),initial,if_neg (by omega),show (-40+↑i+40:Int).toNat=i by omega]

theorem fly (h : ∀i,i< -4 → x i=initial d y i) (g : Idle (drive s c) x (-4) 17)
    (n : Nat) (l : n≤17) : Strip (frame x n) (-40) 36 (layer d s c n) := by
  induction n with
  | zero => rw [Ruler.origin];exact loaded h
  | succ n ih =>
    obtain ⟨q,w,e⟩ := (g n l).small
    obtain ⟨a,_,b⟩ := (checked d s c).2 ⟨n,l⟩
    exact (HiddenTile.Pace.join (ih (by omega)) w a).next.trim (by omega) (b q e)

theorem switch (h : ∀i,i< -4 → x i=initial d y i) (g : Idle (drive s c) x (-4) 17) :
    Fits (run x 17) (face (pulse true (s ^^ d) 1) y) := by
  have w : ∀i : Int,i< -23 → run x 17 i=y i := by
    apply HiddenTile.Restart.realized (c:=clock d) (d:=17) (t:=0)
    · intro i l
      rw [run,h _ (by omega),initial,if_pos (by omega)]
    intro r l
    rw [Nat.zero_add]
    exact (fly h g r (by omega)).trim (by decide) ((checked d s c).2 ⟨r,l⟩).2.1
  have z : Strip (run x 17) (-23) 24 (pulse true (s ^^ d) 1).bits := by
    have a := (fly h g 17 (Nat.le_refl _)).trim (by decide : 24≤36) (checked d s c).1
    intro i l
    rw [show -23+↑i=(-40:Int)+↑i+↑(17:Nat) by omega]
    exact a i l
  intro i l
  by_cases a : i< -23
  · rw [w _ a,face,if_pos a]
  rw [near z (by omega) l,face,if_neg a,if_pos l]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Switch

import Rule30.QueueDialQuadrantParse

/-! Every live launch has a unique successor and a growing interval for physical reads before it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n : Nat)

def count (n : Nat) := 2^(3*n)
def span (n : Nat) := count n * (8008*count n)

theorem many : 0<count n := Nat.two_pow_pos _

theorem room (b : Bool) (v : Word) :
    span n≤cost p (3*n) b v * factor (Bearing.openAt p w n) (cost p (3*n) b v) := by
  have y : count n≤Bearing.openAt p w n := by
    rw [Bearing.openAt,formula]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have z : count n≤cost p (3*n) b v := by
    rw [cost]
    apply Nat.le_trans _ (Nat.le_add_right ..)
    unfold skip count
    split
    · exact Nat.le_refl _
    exact Nat.le_add_right ..
  exact Nat.mul_le_mul z (Nat.le_trans (Nat.mul_le_mul_left _ y) (large ..))

theorem next (l : flow p w n≠[]) :
    ∃d,span n≤d ∧ start p w n+d=start p w (n+1) ∧
      ∀t,advances (meter p w) p.size (data p).length (opening p w n) t ↔ t=d := by
  cases g : flow p w n with
  | nil => exact False.elim (l g)
  | cons b v =>
    have e : Bearing.openAt p w n+cost p (3*n) b v=Bearing.openAt p w (n+1) := by
      rw [Bearing.openAt,Bearing.openAt,Nat.mul_succ,ForwardLoom.Spur.Walker.symbols p w n b v g,
        g,(crossed ..).2]
    exact ⟨_,room p w n b v,by rw [start,start,←e,difference],motion p w n b v g⟩

theorem increase (l : flow p w n≠[]) :
    start p w n+span n≤start p w (n+1) := by
  obtain ⟨_,d,g,_⟩ := next p w n l
  omega

def route (q : Clock) (size len first : Nat) : Nat → Nat → Prop
  | 0,t => t=first
  | j+1,t => ∃u d,route q size len first j u ∧ advances q size len (q.row u) d ∧ t=u+d

theorem running (live : ∀j,flow p w j≠[]) (t : Nat) :
    route (meter p w) p.size (data p).length (start p w 0) n t ↔ t=start p w n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨d,_,g,z⟩ := next p w n (live n)
    rw [route]
    constructor
    · rintro ⟨u,s,l,k,rfl⟩
      rw [(ih _).mp l] at k ⊢
      rw [(z _).mp k,g]
    rintro rfl
    exact ⟨_,d,(ih _).mpr rfl,(z _).mpr rfl,g.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant

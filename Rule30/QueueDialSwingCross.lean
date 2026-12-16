import Rule30.QueueDialCursorResult

/-! The first four positive template returns at a rear cursor. Only the first interval has an unknown phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (agrees seek first beats)
local notation "unitClock" => Portico.unit
def crossings (cap r : Int) (x base : Row) (u v w z : Nat) :=
  first cap r x base u ∧ first cap r (frame x u) base v ∧
  first cap r (frame x (u+v)) base w ∧ first cap r (frame x (u+v+w)) base z

def P (d : Nat) := 2^(d+1)

theorem bound (j : Nat) (v : Word) :
    release (j+1) v≤2*P (j+3*v.length) := by
  rw [release,P,show j+3*v.length+1=j+1+3*v.length by omega,Nat.pow_add _ (j+1),
    Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := bounded v;omega)

variable (q : Clock) (z : q.P=1) (d a : Nat)
include z

theorem later (u v : Nat) (h : P d∣a+u) :
    first q.d (q.tap d) (frame (q.row a) u) q.x v ↔ v=P d := by
  rw [Gong.relative q z,←q.zero]
  exact Cursor.aligned q z _ _ _ _ (by rw [Nat.zero_mod];exact Nat.mod_eq_zero_of_dvd h)

theorem series (u v w s : Nat) :
    crossings q.d (q.tap d) (q.row a) q.x u v w s ↔
      (0<u ∧ u≤P d ∧ P d∣a+u) ∧ v=P d ∧ w=P d ∧ s=P d := by
  have g (h : P d∣a+u) : P d∣a+(u+P d) := by
    rw [←Nat.add_assoc]
    exact Nat.dvd_add h (Nat.dvd_refl _)
  have f (h : P d∣a+u) : P d∣a+(u+P d+P d) := by
    rw [←Nat.add_assoc]
    exact Nat.dvd_add (g h) (Nat.dvd_refl _)
  rw [crossings,Cursor.template q z]
  apply and_congr_right
  intro l
  rw [later q z _ _ _ _ l.2.2]
  apply and_congr_right
  intro e
  rw [show v=P d from e,later q z _ _ _ _ (g l.2.2)]
  apply and_congr_right
  intro y
  rw [show w=P d from y,later q z _ _ _ _ (f l.2.2)]

omit z in
theorem start (h : a≤2*P d) :
    ∃u,0<u ∧ u≤P d ∧ P d∣a+u := by
  have p : 0<P d := Nat.two_pow_pos _
  by_cases g : a<P d
  · exact ⟨P d-a,by omega,by omega,1,by omega⟩
  by_cases y : a<2*P d
  · exact ⟨2*P d-a,by omega,by omega,2,by omega⟩
  exact ⟨P d,p,Nat.le_refl _,3,by omega⟩

omit z in
theorem range (h : a≤2*P d) (u : Nat) (y : 0<u ∧ u≤P d ∧ P d∣a+u) :
    ∃k,1≤k ∧ k≤3 ∧ a+u=P d*k := by
  obtain ⟨l,r,k,e⟩ := y
  refine ⟨k,?_,?_,e⟩
  · by_cases n : k=0
    · rw [n,Nat.mul_zero] at e;omega
    omega
  apply Nat.le_of_not_gt
  intro z
  have g := Nat.mul_le_mul_left (P d) (show 4≤k by omega)
  have p : 0<P d := Nat.two_pow_pos _
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing

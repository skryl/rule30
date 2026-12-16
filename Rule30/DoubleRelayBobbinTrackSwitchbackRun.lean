import Rule30.DoubleRelayBobbinTrackSwitchbackCode
import Rule30.HiddenTileBirchTail

/-! Every state restores the same west after a single turn. The gate and
bridge each provide one protected sensor frame. The detector cannot
start in the gate and can start only once in the bridge. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000

def layers (l h : State) : Nat → Row
  | 0 => fun _=>false
  | n+1 => slot l h (layers l h n)

def west (l h : State) : Row := fun j =>
  if j<0 then layers l h ((-j).toNat/43416+1) j else false

def ReadyAt (l h : State) (x : Row) (s : State) := Ready x (west l h) (label s)
def read (x : Row) (n : Nat) := run x (43416*n+12996) 224
def reg (l h s : State) (v : Nat → Bool) : Nat → State
  | 0 => s
  | n+1 => next l h (reg l h s v n) (v n)

variable {l h s : State} {x y : Row}

theorem stable (i k : Nat) (j : Int) (b : j<0)
    (a : -j≤43416*↑i) (d : -j≤43416*↑k) : layers l h i j=layers l h k j := by
  induction i generalizing k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply slotSame _ _ b
      intro u z e
      exact ih _ _ e (by omega) (by omega)

theorem issued (l h : State) : LeftEq (west l h) (slot l h (west l h)) := by
  intro j b
  rw [west,if_pos b,layers]
  apply slotSame _ _ b
  intro t z e
  rw [west,if_pos e]
  exact stable _ _ _ e (by omega) (by omega)

theorem loaded (a : ReadyAt l h x s) : Ready x (slot l h (west l h)) (label s) :=
  ⟨a.base.trans (issued l h),a.word⟩

theorem turn (a : ReadyAt l h x s) : ReadyAt l h (run x 43416) (next l h s (bit x)) :=
  physical (loaded a)

theorem visit (a : ReadyAt l h x s) (n : Nat) :
    ReadyAt l h (run x (43416*n)) (reg l h s (read x) n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add,reg,read,run_add]
    exact turn ih

theorem watch (a : ReadyAt l h x s) (dense : Bool) {t : Nat} (k : t<43416) :
    mark dense x t ↔ s=.ring ∧ t=15679 := by
  have q := loaded a
  have u := ForwardLoom.B75.Diagonal.returned q (service s)
  have m := tail u
  have e := (face (loaded (turn a))).blank
  by_cases f : t<13570
  · rw [mark,(face q).exact m.blank dense f]
    have b : label s≠5 := by cases s <;> decide
    exact iff_of_false (fun z=>b z.1) (by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt f)
  rw [mark,Beacon.Long.shift,m.exact (by rw [←run_add];exact e) dense (by omega),flag]
  exact and_congr_right (fun _=>by omega)

theorem monitor (a : ReadyAt l h x s) (dense : Bool) (t : Nat) :
    mark dense x t ↔ ∃n,t=43416*n+15679 ∧ reg l h s (read x) n=.ring := by
  constructor
  · intro f
    have z : mark dense (run x (43416*(t/43416))) (t%43416) := by
      rw [mark,←Beacon.Long.shift,Nat.div_add_mod];exact f
    obtain ⟨u,d⟩ := (watch (visit a _) dense (by omega)).mp z
    exact ⟨_,by omega,u⟩
  rintro ⟨n,rfl,g⟩
  rw [mark,Beacon.Long.shift]
  exact (watch (visit a n) dense (by decide : 15679<43416)).mpr ⟨g,rfl⟩

end Rule30.TrackChime.Switchback

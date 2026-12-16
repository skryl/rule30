import Rule30.DoubleRelayBobbinTrackSwitchbackJumpInput

/-! The truth-table output selects both the next site and its instruction
address. The column issues a distinct advance warning on either path. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def detour (r : Bool) := if r then 45870 else 0
def alert (r : Bool) := if r then 15679 else 2109
def lead (r : Bool) := if r then 43187 else 10865
def advance (j : Nat) (r : Bool) := j+1+r.toNat
def interval (b r : Bool) := entry b+(detour r+inputTick r)
def announced (b r : Bool) := entry b+alert r
def gap (b r : Bool) := lead b+announced b r

theorem timing (b r : Bool) :
    announced b r+lead r=interval b r ∧
    34983≤announced b r ∧ announced b r<interval b r ∧
    7534+3331≤lead r := by decide +revert

theorem separated (b : Bool) : interval b true=interval b false+45892 := by
  decide +revert

theorem identify {b v r q : Bool} (h : gap b r=gap v q) : b=v ∧ r=q := by
  exact (by decide : ∀b v r q : Bool,gap b r=gap v q → b=v ∧ r=q) b v r q h

variable {w : Program} {j t : Nat} {d v r : Bool}

theorem resume (a : Placed w j x (destination r)) :
    Placed w (j+r.toNat) (run x (detour r)) (late r) := by
  cases r
  · exact a
  exact (jump a).1

theorem nextPin (a : Placed w j x (destination r)) :
    Open w (j+r.toNat) (run x (detour r+inputTick r)) r := by
  rw [run_add]
  exact openAt (resume a)

theorem early (a : Placed w j x (late b)) (l : t<inputTick b) (d : Bool) :
    mark d x t ↔ b=false ∧ t=2109 := by
  obtain ⟨r,c⟩ := ask a
  have g := (gateFrame (issued r)).blank
  exact c.2 g d t (by cases b <;> unfold inputTick at l <;> simp at l <;> omega)

theorem sign (a : Placed w j x (destination r)) (l : t<detour r+inputTick r) (d : Bool) :
    mark d x t ↔ t=alert r := by
  cases r with
  | false =>
    have e : Placed w j x (late false) := a
    have q : t<inputTick false := by
      rw [show detour false=0 by rfl,Nat.zero_add] at l;exact l
    exact (early e q d).trans (and_iff_right rfl)
  | true =>
    obtain ⟨e,u⟩ := jump a
    by_cases k : t<45870
    · exact u.2 (gateFrame (issued e)).blank d t k
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
    have f : Placed w (j+1) (run x 45870) (late true) := e
    rw [show detour true=45870 by rfl] at l
    rw [mark,Beacon.Long.shift]
    exact (early f (by omega : i<_) d).trans (by simp [alert];omega)

theorem again (a : Open w j x b) :
    Open w (advance j (choice w j x b)) (run x (interval b (choice w j x b)))
      (choice w j x b) := by
  rw [interval,run_add]
  exact nextPin (written a)

theorem heard (a : Open w j x b) (d : Bool) (l : t<interval b (choice w j x b)) :
    mark d x t ↔ t=announced b (choice w j x b) := by
  by_cases u : t<entry b
  · exact iff_of_false (quiet a d u) (by unfold announced;omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  unfold interval at l
  rw [mark,Beacon.Long.shift]
  exact (sign (written a) (by omega : i<_) d).trans (by unfold announced;omega)

theorem steer (a : Open w j x b) (v : Bool) :
    let y := edit x b v
    let r := eval (w j) b v
    (∀k : Int,k≠site b → y k=x k) ∧
    Open w (advance j r) (run y (interval b r)) r ∧
    ∀d t,t<interval b r → (mark d y t ↔ t=announced b r) := by
  intro y r
  have s := edited a v
  have e : choice w j y b=r := by
    have q : y (site b)=v := if_pos rfl
    rw [choice,q]
  rw [←e]
  exact ⟨fun _ l=>if_neg l,again s,fun d _ l=>heard s d l⟩

end Rule30.TrackChime.Switchback.Fork.Jump

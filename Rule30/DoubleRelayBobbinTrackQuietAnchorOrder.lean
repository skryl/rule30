import Rule30.DoubleRelayBobbinTrackQuietAnchorRay

/-! Each observation has a real slot before all the commands it
licenses. If there are no such commands, the following observation
still occurs strictly later on the same moving ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def commandTime (k : Nat) (s : Hands) (r : Nat) := late k (Quiet.date k s) (2*r+1)

theorem command_formula (k : Nat) (s : Hands) (r : Nat) :
    commandTime k s r=s.elapsed+2^k*(5+8*r) := by
  rw [commandTime,late,Quiet.date,Nat.add_assoc,Nat.pow_add 2 k 2,
    Nat.mul_assoc (2^k),show 5+8*r=1+2^2*(2*r+1) by omega,Nat.mul_add (2^k) 1,Nat.mul_one]

theorem bracket (k : Nat) (s : Hands) {r t : Nat} (l : r<t) :
    time k s r<commandTime k s r ∧ commandTime k s r<time k s t := by
  have q : offset k=1 ∨ offset k=3 := by unfold offset;split <;> simp
  rw [time,time,command_formula]
  constructor <;> exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

def command (p : CTS.Program) (m : Nat) (x : Row) (k r : Nat) :=
  commandTime k (hands p m x k) r

theorem reads (p : CTS.Program) (w : Word) (k r : Nat) :
    ray (board w) k (command p w.length (board w) k r)=bit p w.length (board w) k := by
  rw [command,commandTime,periodic]
  rfl

theorem strict (p : CTS.Program) (m : Nat) (x : Row) (r : Nat) {i j : Nat} (l : i<j) :
    command p m x i r<command p m x j r := by
  have g : Quiet.date i (hands p m x i)<Quiet.date j (hands p m x j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i=j
      · rw [e];exact later _ _ _ _
      exact Nat.lt_trans (ih (by omega)) (later _ _ _ _)
  have b := Nat.mul_le_mul_right (2*r+1) (Nat.pow_le_pow_right
    (by decide : 0<2) (by omega : i+2≤j+2))
  unfold command commandTime late
  omega

theorem weak (p : CTS.Program) (m : Nat) (x : Row) (r : Nat) {i j : Nat} (l : i≤j) :
    command p m x i r≤command p m x j r := by
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · exact Nat.le_refl _
  exact Nat.le_of_lt (strict _ _ _ _ a)

variable (p : CTS.Program) (w : Word)
local notation "X" => board w
local notation "V" => visit p w.length X

theorem next (j : Nat) : V j ≤ V (j+1) := by
  rw [visit,visit,Nat.mul_succ]
  exact Nat.le_trans (step p w (2*j)) (step p w (2*j+1))

theorem span (j : Nat) {r t : Nat} (h : r<t) :
    date p w.length X j r < command p w.length X (V j) r ∧
    command p w.length X (V j) r ≤ command p w.length X (V (j+1)) r ∧
    command p w.length X (V (j+1)) r < date p w.length X (j+1) t :=
  ⟨(bracket _ _ h).1,weak _ _ _ _ (next p w j),(bracket _ _ h).2⟩

theorem ordered (j : Nat) {r t : Nat} (h : r<t) :
    date p w.length X j r < date p w.length X (j+1) t := by
  obtain ⟨a,b,c⟩ := span p w j h
  omega

theorem inside (j i : Nat) {r t : Nat} (h : r<t) (a : V j≤i) (b : i<V (j+1)) :
    date p w.length X j r < command p w.length X i r ∧
    command p w.length X i r < date p w.length X (j+1) t := by
  obtain ⟨u,_,v⟩ := span p w j h
  exact ⟨Nat.lt_of_lt_of_le u (weak _ _ _ _ a),Nat.lt_trans (strict _ _ _ _ b) v⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor

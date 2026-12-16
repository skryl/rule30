import Rule30.TrackLyricResult

/-! The high bit of the eleventh octal digit can select a periodic
physical gate. Change the arrival time, without branching on this bit.
Even the original Lyric bound on delay allows the entire quotient. -/
namespace Rule30.TrackLyric.Slew
open Rotor.Front.Pair.Compass
open Queue (body)
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (blockTime Ongoing)
open TrackAria (S rank period beginAt)
set_option Elab.async false
set_option maxHeartbeats 550000

/-- Adding 1 cannot carry into a later digit of a 4/6 word. -/
theorem digit (j : Nat) (w : Word) (c : Nat) (h : c≤1) :
    (body w+c)/2^(3*j+2)%2=if w.length≤j then 0 else 1 := by
  induction j generalizing c w with
  | zero =>
    cases w with
    | nil => simp [Queue.body];omega
    | cons b w =>
      rw [Queue.body,List.length_cons,if_neg (by omega)]
      have : b.toNat≤1 := by cases b <;> decide
      omega
  | succ j ih =>
    cases w with
    | nil =>
      have b := Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2≤3*(j+1)+2)
      rw [Queue.body,Nat.zero_add,Nat.div_eq_of_lt (by omega)]
      simp
    | cons b w =>
      have : b.toNat≤1 := by cases b <;> decide
      rw [Queue.body,show 3*(j+1)+2=3+(3*j+2) by omega,Nat.pow_add,
        ← Nat.div_div_eq_div_mul,show (4+2*b.toNat+8*body w+c)/2^3=body w+0 by omega,
        ih w 0 (by decide),List.length_cons]
      simp

/-- Slot number for a normalized age v and any positive timing anchor z. -/
def stamp (z v : Nat) := 14*z+5+7*(v/2^32)

theorem phase (z : Nat) (w : Word) :
    stamp z (body w+1)%14=if w.length≤10 then 5 else 12 := by
  have e := digit 10 w 1 (by decide)
  unfold stamp
  split <;> split at e <;> omega

theorem admitted (z : Nat) (w : Word) :
    stamp z (body w+1)%14=5 ↔ w.length≤10 := by
  rw [phase]
  split <;> omega

/-- Adding any multiple of fourteen whole slots preserves the decision. -/
theorem delayed (z : Nat) (w : Word) (n : Nat) :
    (stamp z (body w+1)+14*n)%14=5 ↔ w.length≤10 := by
  rw [Nat.add_mul_mod_self_left,admitted]

def lag (v : Nat) := 7*blockTime*(v/2^32)

theorem aligned (z v : Nat) :
    optional z+lag v=blockTime*stamp (2^39*z) v := by
  unfold optional beginAt lag S stamp blockTime
  omega

theorem rejected (r i : Nat)
    (h : blockTime*i=start r ∨ blockTime*i=gate r ∨ blockTime*i=finish r) :
    i%14≠5 := by
  obtain ⟨a,b,c⟩ := residues r
  unfold blockTime at h
  omega

theorem roomy (r : Nat) : 3*(r*r+r)≤6*index r := by
  cases r with
  | zero => decide
  | succ n =>
    unfold index
    have := Nat.le_mul_of_pos_right ((n+1)*(n+1)) (by omega : 0<n+1)
    omega

variable {P : CTS.Program} {u : Word} (q : Ongoing P u)

def lane (P : CTS.Program) (u : Word) (keep : Nat → Bool) : Lane :=
  fun k => if keep k then some (lag (body (line P u k)+1)) else none

include q in
theorem legal (keep : Nat → Bool) : Drop P u (lane P u keep) := by
  intro k d a
  unfold lane at a
  split at a
  · rw [← Option.some.inj a]
    refine ⟨?_,Nat.dvd_mul_right ..⟩
    have v := Nat.le_trans (Queue.bounded (line P u k))
      (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (Nat.mul_le_mul_left _ (fits q k)) (roomy _)))
    unfold lag span period rank
    exact Nat.mul_le_mul (by decide : 7*blockTime≤S) (by omega)
  contradiction

theorem recurring (keep : Nat → Bool) (h : ∀t,∃i,keep (t+40*i)=true) :
    Fair (lane P u keep) := by
  intro t
  obtain ⟨i,a⟩ := h t
  exact ⟨i,_,by rw [lane,if_pos a]⟩

end Rule30.TrackLyric.Slew

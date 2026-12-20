import Rule30.TrackSpoolQuotientDelaySpread
import Rule30.TrackSpoolQuotientDelayOrder

/-!
Choose gaps so that every bit is visible literally at one known cell.
Small prefix charges have not reached the next selected tap. The bit
at that tap toggles under its own charge. Larger charges leave it
unchanged. This sufficient spacing is deliberately very expensive.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
open Order (Word)

def room (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => 2^(f i+1)

structure Layout where
  pos : Nat → Nat
  grows : ∀i,pos i<pos (i+1)
  safe : ∀i m,m<room pos i → seen m (pos i)=false

def wide : Nat → Nat
  | 0 => 293
  | i+1 => 293+136*2^(wide i+1)

def standard : Layout where
  pos := wide
  grows i := by
    have h : wide i+1<2^(wide i+1) := Nat.lt_two_pow_self
    change wide i<293+136*2^(wide i+1)
    omega
  safe i m h := by
    apply dark
    cases i <;> rw [room] at h <;> rw [wide] <;> omega

namespace Layout
variable (l : Layout)

def weight (i : Nat) := 2^(l.pos i)
def part (i : Nat) (b : Bool) := if b then l.weight i else 0
def pack (i : Nat) : Word → Nat
  | [] => 0
  | b::v => l.part i b + pack (i+1) v

theorem ordered {i j : Nat} (h : i<j) : l.pos i<l.pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := l.grows j
    by_cases e : i=j
    · exact e ▸ g
    exact Nat.lt_trans (ih (by omega)) g

theorem fits (i : Nat) : room l.pos i≤l.weight i := by
  cases i with
  | zero => exact Nat.two_pow_pos _
  | succ i => exact Nat.pow_le_pow_right (by decide) (l.grows i)

theorem forward (i m : Nat) (h : m<room l.pos i) (b : Bool) :
    m+l.part i b<room l.pos (i+1) := by
  have g := l.fits i
  rw [room,Nat.pow_succ,part]
  unfold weight at *
  split <;> omega

theorem multiple (i : Nat) (w : Word) : l.weight i ∣ l.pack i w := by
  induction w generalizing i with
  | nil => rw [pack];exact Nat.dvd_zero _
  | cons b w ih =>
    rw [pack]
    apply Nat.dvd_add
    · rw [part]
      split
      · exact Nat.dvd_refl _
      exact Nat.dvd_zero _
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt (l.grows i))) (ih _)

theorem first (i m : Nat) (h : m<room l.pos i) (b : Bool) (w : Word) :
    seen (m+l.pack i (b::w)) (l.pos i)=b := by
  obtain ⟨k,e⟩ := l.multiple (i+1) w
  rw [pack,e,←Nat.add_assoc,weight,seen,dial.periodic lawful _ _ _ (l.grows i)]
  have f := l.safe i m h
  cases b with
  | false => simpa [part,seen] using f
  | true =>
    rw [part,if_pos rfl,weight,dial.flip lawful]
    rw [seen] at f
    rw [f]
    rfl

theorem read (i m : Nat) (h : m<room l.pos i) (w : Word) (k : Nat) (r : k<w.length) :
    seen (m+l.pack i w) (l.pos (i+k))=w[k] := by
  induction w generalizing i m k with
  | nil => simp at r
  | cons b w ih =>
    cases k with
    | zero => exact l.first i m h b w
    | succ k =>
      rw [pack,←Nat.add_assoc,show i+(k+1)=i+1+k by omega,List.getElem_cons_succ]
      exact ih _ _ (l.forward i m h b) k (by simp at r;exact r)

theorem clean (w : Word) (k : Nat) (r : k<w.length) :
    seen (l.pack 0 w) (l.pos k)=w[k] := by
  simpa using l.read 0 0 (by rw [room];decide) w k r

end Layout
end Rule30.TrackSpool.Quotient.Delay.Spread

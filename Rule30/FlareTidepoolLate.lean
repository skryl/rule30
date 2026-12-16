import Rule30.FlareTidepoolCone

/-! One literal data bit 502 cells east changes the stationary
sample for the first time after 1344 updates. The farther eastern
tail beyond the cone is completely arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000

def pair (v : Nat) : Nat → Nat × Nat × Bool
  | 0 => (0,v,true)
  | n+1 =>
    let p := pair v n
    (update n p.1,update n p.2.1,p.2.2 && (p.1.testBit 0 == p.2.1.testBit 0))

def showBoth (v t : Nat) :=
  let p := pair v t
  (p.2.2 && !p.1.testBit 0 && p.2.1.testBit 0)

private theorem data : showBoth (1 <<< 502) 1344=true := by decide +kernel

theorem contents (v t : Nat) :
    (pair v t).1=packed 0 t ∧ (pair v t).2.1=packed v t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => simp [pair,packed,ih.1,ih.2]

theorem equality {v : Nat} (h : (pair v t).2.2=true) (l : u<t) :
    (packed 0 u).testBit 0=(packed v u).testBit 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [pair] at h
    have g := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|a
    · rw [←(contents v u).1,←(contents v u).2]
      exact eq_of_beq g.2
    exact ih g.1 a

def gap (b : Bool) (x : Row) : Row := fun i =>
  if i<1343 then decide (i=500) && b else x i

theorem agreement (b : Bool) (x : Row) :
    Matches (gap b x) 1343 (b.toNat <<< 500) := by
  intro i l
  rw [gap,if_pos (by omega)]
  cases b
  · simp
  rw [show true.toNat <<< 500=2^500 by decide,Nat.testBit_two_pow]
  simp [eq_comm];omega

theorem opened : Opens 1344 := by unfold Opens;decide

theorem measured (b : Bool) (x : Row) : sample (gap b x) 1344=b := by
  have h := data
  simp only [showBoth,Bool.and_eq_true,Bool.not_eq_true,
    (contents (1 <<< 502) 1344).1,(contents (1 <<< 502) 1344).2] at h
  rw [execute (agreement b x) (Nat.le_refl 1344)]
  cases b
  · simpa using h.1.2
  exact h.2

theorem identical (x y : Row) (l : t<1344) :
    sample (gap false x) t=sample (gap true y) t := by
  have h := data
  simp only [showBoth,Bool.and_eq_true] at h
  rw [execute (agreement false x) (by omega),execute (agreement true y) (by omega)]
  exact equality h.1.1 l

theorem late (b : Bool) (x : Row) :
    Column.detects (install 1344 (gap b x)) ↔ b=true := by
  rw [detects _ opened,measured]

theorem onlyAt (b : Bool) (x : Row) (u : Nat) :
    Column.Heartbeat.breaks (install 1344 (gap b x)) u ↔ b=true ∧ 87951=u := by
  rw [heard _ opened,measured,show Pin.due 1344=87951 by decide]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool

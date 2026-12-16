import Rule30.QueueVetoLastSeed

/-! Two earlier raw samples on the same orbit calibrate the
two taps. The earlier date is strictly before every authentic
launch of that rank. A common extra wait is unrestricted. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open Ruler (frame)
open Copper.GuardFork (Socket)
open Queue.Binary (Loaded)

variable (p : Program) (w : Word)

def date (n : Nat) := (origin p w).P*n

def sample (i n s : Nat) :=
  run ((encode p).row w) (date p w n+s)
    ((origin p w).tap i+↑(date p w n+s))

def rawPair (j n s : Nat) := (sample p w (j+1) n s,sample p w (j+2) n s)

def seen (j t s : Nat) :=
  rawPair p w j (epoch w+t) s=rawPair p w j (2^j) s

theorem physical (j n s : Nat) :
    rawPair p w j n s=pair (origin p w) j (frame ((origin p w).row n) s) := by
  rw [Clock.row,←Ruler.add];rfl

theorem calibrate (j s : Nat) :
    pair (origin p w) j (frame (reference (origin p w) j) s)=rawPair p w j (2^j) s := by
  let c := origin p w
  have h : c.offset (age j [true]) (j+3)=2^j+2^(j+3)*2 := by
    rw [Clock.offset,show c.E=0 from rfl,age,show body [true]=2 from rfl,Nat.pow_add]
    omega
  have f (i : Nat) (l : i<j+3) :
      frame (reference c j) s (c.tap i)=frame (c.row (2^j)) s (c.tap i) := by
    rw [reference,h]
    apply Ruler.same (a:=c.tap i) _ _ _ (Int.le_refl _)
    exact fun _ v => c.periodic _ _ _ _ (Int.lt_of_lt_of_le (c.decreasing l) v)
  rw [physical]
  exact Prod.ext (f _ (by omega)) (f _ (by omega))

theorem direct (j t s : Nat) :
    seen p w j t s ↔ compareAt (origin p w) j (epoch w+t) s := by
  rw [seen,compareAt,calibrate,physical]

theorem initialAge : (clock p w).E=age 0 (input w) := rfl

variable {p w} {j t : Nat}

theorem launch (h : Route p (clock p w) j t) :
    epoch w+t=age j (path p w j).tape := by
  obtain ⟨l,rfl⟩ := (route (loaded p w) (initialAge p w) j t).mp h
  exact (Queue.Binary.reaches (initialAge p w) l).2.1

theorem earlier (h : Route p (clock p w) j t) (s : Nat) :
    date p w (2^j)+s<date p w (epoch w+t)+s := by
  rw [launch h,age,date,date]
  apply Nat.add_lt_add_right
  apply Nat.mul_lt_mul_of_pos_left _ (origin p w).positive
  rw [←Nat.mul_one (2^j)]
  rw [Nat.mul_assoc,Nat.one_mul]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem authentic (h : Route p (clock p w) j t) (s : Nat) :
    seen p w j t s ↔ Final (path p w j) := by
  rw [direct]
  have r : (origin p w).E+(epoch w+t)=age j (path p w j).tape :=
    (Nat.zero_add _).trans (launch h)
  rw [delayed r]
  exact (shaped p w j).exact.1.trans (shaped p w j).exact.2

theorem alarm (p : Program) (w : Word) (s : Nat) :
    Halts next halted (initial p w) ↔
      ∃j t,Route p (clock p w) j t ∧ seen p w j t s := by
  rw [detect (loaded p w) (initialAge p w) s]
  apply exists_congr
  intro i
  apply exists_congr
  intro u
  exact and_congr_right fun h =>
    (recognized (loaded p w) (initialAge p w) h s).trans (authentic h s).symm

end Rule30.QueueVeto.Last

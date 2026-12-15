import Rule30.WatchHeadSentryInstall
import Rule30.CompassQueueAlarmCode

/-! A literal copy-program installation. The same fifteen-bit spacer and receiver accompany either one-bit tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)
open Ruler (frame)
abbrev q := panel repeatOne

theorem pace : q.P=64 := by rw [q,panel,Alarm.payload];rfl

theorem compact (t i : Nat) :
    (Ray.walk (15<<<19) t).testBit i=frame Alarm.seed t (-19+↑i) := by
  induction t generalizing i with
  | zero =>
    rw [Ray.walk,Ruler.origin,Alarm.seed_bit,Nat.testBit_shiftLeft,show 15=2^4-1 by decide,
      Nat.testBit_two_pow_sub_one,Bool.eq_iff_iff,Bool.and_eq_true]
    simp only [decide_eq_true_eq];omega
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih,ih,ih,frame,frame,frame,frame,run,Rule30.step]
    congr 2 <;> omega

theorem streamBit (n i : Nat) :
    q.stream n (-19+↑i)=(Ray.walk (15<<<19) (64*n+1)).testBit i := by
  rw [q.fromSeed,pace,compact]
  rfl

set_option maxRecDepth 3000 in
theorem tapFour : q.tap 4= -19 := by
  have h : Rightmost (q.stream 16) (q.stream 0) (-19) := by
    have u : Ray.walk (15<<<19) (64*16+1)=Ray.walk (15<<<19) (64*0+1) ^^^ 1 := by
      decide +kernel
    constructor
    · change q.stream 16 (-19+↑(0:Nat))≠q.stream 0 (-19+↑(0:Nat))
      rw [streamBit,streamBit,u,Nat.testBit_xor]
      cases (Ray.walk (15<<<19) (64*0+1)).testBit 0 <;> decide
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -19+↑j := ⟨(i+19).toNat,by omega⟩
    rw [streamBit,streamBit,u,Nat.testBit_xor,
      show (1:Nat).testBit j=false from Nat.testBit_lt_two_pow
        (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self),Bool.xor_false]
  rcases Int.lt_trichotomy (q.tap 4) (-19) with a|a|a
  · exact False.elim (h.1 (q.periodic 0 4 1 _ a))
  · exact a
  have b := h.2 _ a
  rw [show 16=2^4*1 by decide,q.active,q.starts] at b
  contradiction

def top (v : Bool) : Nat := if v then 0x4602f3 else 0x460278

set_option maxRecDepth 2000 in
theorem header (v : Bool) :
    Station.suffix repeatOne [v] (q.tap 4)=top v := by
  have a : Ray.walk (15<<<19) (64*launch 0 [v]+1)=top v := by cases v <;> decide +kernel
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Station.unpack,Queue.encoded,tapFour,install,Panel.deck]
  exact (streamBit _ _).trans (congrArg (fun z : Nat => z.testBit i) a)

def fuel (v : Bool) : Nat := 0x7e4a + 2^15*top v
def board (v : Bool) := mount repeatOne [v] 4 15 0x7e4a

theorem placed (v : Bool) : (board v).x=installed (fuel v) := by
  change installed (input repeatOne [v] 4 15 0x7e4a)=_
  rw [input,header];rfl

theorem lawful (v : Bool) : valid (fuel v) := by cases v <;> decide

theorem located (v : Bool) :
    (board v).d=63 ∧ (board v).deck.tap 4= -19 := by
  have a : (board v).deck.tap 4=q.tap 4 := (board v).deck.early 4 (Nat.le_refl _)
  change 29+↑(15:Nat)-q.tap 4=63 ∧ _
  rw [a,tapFour]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry

import Rule30.WatchHeadCanalSoloTripleResult

/-! An actual Track bit can cause two different launch times,
with a common first miss and a regenerated decision after that miss. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Edge (endWidth roll_first)
open Triple (validStep nextStep)
open Retry (Ready slot)

def path : Nat → Nat → List Nat → Nat → Nat → Bool
  | n,w,[],d,v => decide (d≤n) && agree d w v
  | n,w,m::ls,d,v => validStep n w m && path m (rawStep w) ls d v

variable {x : Row} {j : Int} {n w d v : Nat} {ls : List Nat}

theorem walk (h : Prefix x j n w) (a : path n w ls d v=true) :
    Prefix (run x (11*ls.length)) (j+↑ls.length) d v := by
  induction ls generalizing x j n w with
  | nil =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at a
    simpa only [List.length_nil,Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
      using h.shorten a.1 a.2
  | cons m ls ih =>
    simp only [path,Bool.and_eq_true] at a
    rw [List.length_cons,show 11*(ls.length+1)=11+11*ls.length by omega,
      run_add,Int.natCast_succ,show j+(↑ls.length+1)=j+1+↑ls.length by omega]
    exact ih (nextStep h a.1) a.2

inductive Mode where
  | control | quick | direct | late
  deriving DecidableEq

namespace Mode

def width : Mode → Nat
  | control => 46
  | quick => 44
  | direct => 52
  | late => 56

def word : Mode → Nat
  | control => 0x29c0ea9c7f2a
  | quick => 0xc80ea9c7f2a
  | direct => 0x62880ea9c7f2a
  | late => 0xad2080ea9c7f2a

def inhibit : Mode → Bool
  | control => true
  | _ => false

def prompt : Mode → Bool
  | late => false
  | _ => true

def pin (m : Mode) (p : Bool) := m.word ^^^ ((m.inhibit != p).toNat <<< 38)
def staged (m : Mode) (p : Bool) (x : Row) (j : Int) := Prefix x j m.width (m.pin p)

theorem same (m : Mode) : m.pin m.inhibit=m.word := by cases m <;> decide +kernel

end Mode

def seed := 0x455f8f9322a9c7f2a
def input (b : Bool) := join 1 71 seed b.toNat

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice

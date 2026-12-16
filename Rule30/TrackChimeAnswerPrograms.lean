import Rule30.TrackChimeAnswerResult

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! A balanced end marker always sends an explicit negative
answer if no earlier block has transmitted. These are separate
encodings for unrestricted OR and two independent XOR inputs. -/

def array : Word → Stream
  | [] => [(true,true)]
  | b::v => (b,false)::array v
def test : Nat → Bool → Bool → Stream
  | 0,a,b => [(a,b),(true,true)]
  | n+1,a,b => (false,false)::test n a b
def truth (v : Word) := decide (0<pop v)

theorem array_size (v : Word) : (array v).length=v.length+1 := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [array,List.length_cons,List.length_cons,ih]

theorem test_size (n : Nat) (a b : Bool) : (test n a b).length=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [test,List.length_cons,ih]

theorem totals (v : Word) : up (array v)=1+pop v ∧ down (array v)=1 := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    change b.toNat+up (array v)=1+pop (b::v) ∧ 0+down (array v)=1
    rw [pop];omega

theorem or_gate (v : Word) : Valid (array v) (truth v) := by
  constructor
  · induction v with
    | nil => rfl
    | cons b v ih =>
      cases b
      · change query (array v)=some (decide (0<0+pop v))
        rw [Nat.zero_add]
        exact ih
      change some true=some (decide (0<pop (true::v)))
      rw [pop,Bool.toNat_true,decide_eq_true (by omega : 0<1+pop v)]
  rw [truth,decide_eq_true_eq,(totals v).1,(totals v).2];omega

theorem xor_gate (n : Nat) (a b : Bool) : Valid (test n a b) (a ^^ b) := by
  induction n with
  | zero =>
    unfold Valid
    cases a <;> cases b <;> decide +kernel
  | succ n ih =>
    change query (test n a b)=some (a ^^ b) ∧
      ((a ^^ b)=true ↔ 0+up (test n a b)≠0+down (test n a b))
    rw [Nat.zero_add,Nat.zero_add]
    exact ih

theorem or_reply (v : Word) (r : Nat) (h : fits (v.length+1) r) :
    ∃t,First (install (array v) r) (truth v) t ∧
      ∀i,t<(mount (array v) r).tick i := by
  have q : fits (array v).length r := by rw [array_size];exact h
  obtain ⟨t,j⟩ := Valid.reply q (or_gate v)
  exact ⟨t,j,Valid.early q (or_gate v) j⟩

theorem xor_reply (n : Nat) (a b : Bool) (r : Nat) (h : fits (n+2) r) :
    ∃t,First (install (test n a b) r) (a ^^ b) t ∧
      ∀i,t<(mount (test n a b) r).tick i := by
  have q : fits (test n a b).length r := by rw [test_size];exact h
  obtain ⟨t,j⟩ := Valid.reply q (xor_gate n a b)
  exact ⟨t,j,Valid.early q (xor_gate n a b) j⟩

theorem discrepancy :
    query [(true,false),(false,true)]=some true ∧
    up [(true,false),(false,true)]=down [(true,false),(false,true)] := by decide +kernel

end Rule30.TrackChime.Answer

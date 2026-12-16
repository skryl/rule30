import Rule30.QueueVetoSurfTap

/-! On all sixteen trajectories the generated pair may change,
but the cyclic program is fixed. Command two starts with the
changed second bit and any zero written by the changed first. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

structure Job where
  a : Bool
  b : Bool
  w : Word
  i : Bool
  j : Bool

namespace Job

variable (u : Job)

def p := u.a ^^ u.i
def q := u.b ^^ u.j
def halt := answer u.p u.q
def program := Surf.program u.a u.b u.w
def second : CTS.Config u.program := Surf.second u.a u.b u.w u.p u.q
def state (n : Nat) := iterateSource CTS.next u.second n
def tape (n : Nat) := (u.state n).tape
def epoch := due u.p
def contact := 1+u.epoch
def raw := Surf.row u.a u.b u.w
def movie := path u.raw (plan u.a u.b u.i u.j)
def post := u.movie u.contact
def column (t : Nat) := u.movie t 6

theorem bound : 32≤u.epoch ∧ u.epoch≤64 := by unfold epoch due;split <;> decide

theorem unchanged {t : Nat} (l : u.contact<t) : plan u.a u.b u.i u.j t=none := by
  have h := u.bound
  unfold contact at l
  rw [plan,if_neg (by omega),if_neg (by change ¬(t=u.contact ∧ u.j=true);unfold contact;omega)]

theorem future (n : Nat) : u.movie (u.contact+n)=run u.post n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold movie at *
    rw [←Nat.add_assoc u.contact n 1,path,u.unchanged (by omega),ih,run]
    rfl

theorem next (n : Nat) : u.state (n+1)=CTS.next (u.state n) := by
  have h (c : CTS.Config u.program) (m : Nat) :
      iterateSource CTS.next c (m+1)=CTS.next (iterateSource CTS.next c m) := by
    induction m generalizing c with
    | zero => rfl
    | succ m ih => exact ih (CTS.next c)
  exact h _ _

theorem phase (n : Nat) (h : u.tape n≠[]) : (u.state n).phase=cursor u.program (2+n) := by
  unfold tape at h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [u.next,CTS.next] at h ⊢
    cases a : (u.state n).tape with
    | nil => simp [a] at h
    | cons b w =>
      have e := ih (by rw [a];simp)
      simp only [e]
      apply Fin.ext
      exact Nat.mod_add_mod _ _ _

theorem update {n : Nat} {b : Bool} {w : Word} (h : u.tape n=b::w) :
    u.tape (n+1)=w++Veil.issue u.program (2+n) b := by
  have g := u.phase n (by rw [h];simp)
  unfold tape at h ⊢
  rw [u.next,CTS.next,h]
  cases b <;> simp [g,Veil.issue,table]

theorem earlier (n : Nat) (h : u.tape n≠[]) : ∀k<n,u.tape k≠[] := by
  induction n with
  | zero => omega
  | succ n ih =>
    have l : u.tape n≠[] := by
      intro e
      apply h
      unfold tape at e ⊢
      rw [u.next,CTS.next,e,e]
    intro k b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|g
    · exact l
    exact ih l k g

theorem growth (h : u.halt=false) (n : Nat) : n+8≤11*(u.tape n).length :=
  Surf.grows u.a u.b u.w u.p u.q h n

theorem live (h : u.halt=false) (n : Nat) : u.tape n≠[] := by
  intro e
  have z := u.growth h n
  rw [e,List.length_nil] at z
  omega

theorem verdict : heard u.column ↔ Halts CTS.next CTS.halted u.second :=
  Surf.diagnostic u.a u.b u.w u.i u.j

end Job

end Rule30.QueueVeto.Sail

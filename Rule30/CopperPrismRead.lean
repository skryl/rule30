import Rule30.CopperPrismVeto

/-! Every earlier bit, including the complete missed 0110 sequence, is exposed as a literal raw bit on its own moving queue rank. The moving execution continues after the selected contact. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (j : Nat)
local notation "q" => socket p w j
local notation "v" => input w
def rank (i : Nat) : Int := (q).clock.tap (i+1)
def point (i : Nat) : Int := rank p w j i-(q).station+↑((q).time v i)
def sample (i : Nat) : Bool := run (x p w j) ((q).time v i) (point p w j i)

theorem ahead (i : Nat) (l : i≤command j) : (q).ray≤rank p w j i := by
  rcases Nat.eq_or_lt_of_le l with rfl|z
  · exact Int.le_refl _
  exact Int.le_of_lt ((q).clock.decreasing (Nat.succ_lt_succ z))

theorem genuine (i : Nat) (l : i≤command j) :
    ((q).sender v).tap (i+1)=rank p w j i := by
  have h := (q).clock.front ((q).entry v) (i+1)
  rw [(q).clock.add] at h
  exact (((q).sender v).change _).unique (GuardMeet.transfer h
    (fun k e => (q).above v k (Int.le_trans (ahead p w j i l) (Int.le_of_lt e))))

theorem measured (i : Nat) (l : i≤command j) :
    sample p w j i=(current p w i).tape.headD true := by
  unfold sample point
  change frame (x p w j) ((q).time v i) (rank p w j i-(q).station)=_
  rw [board,Socket.physical,Ruler.same ((q).above v) _ _ (ahead p w j i l)]
  change frame ((q).clock.row ((q).entry v)) ((q).clock.P*((q).strobe v i)) _=_
  have e : age 0 v+(q).strobe v i=age i (current p w i).tape :=
    Nat.add_sub_of_le (ageBound p w i)
  rw [←(q).clock.add,Socket.entry,Nat.add_assoc,e,rank]
  cases (current p w i).tape with
  | nil =>
    rw [zeroAge,←Nat.add_assoc,(q).clock.stride,Socket.bias,
      GuardBank.adjusted (q).clock ((q).command+1) i (Nat.lt_succ_of_le l)]
    rfl
  | cons b y =>
    rw [GuardMarch.phase,←Nat.add_assoc,(q).clock.stride,Socket.bias,
      GuardBank.adjusted (q).clock ((q).command+1) i (Nat.lt_succ_of_le l)]
    cases b <;> simp [Bool.toNat] <;> omega

theorem exposed (i : Nat) (l : i≤command j) :
    run (x p w j) ((q).time v i)
      (((q).sender v).tap (i+1)-(q).station+↑((q).time v i))=
      (current p w i).tape.headD true := by
  rw [genuine p w j i l]
  exact measured p w j i l

theorem parseAt (i : Nat) (h : live (program p) v i) : (q).reads v i :=
  (q).genuine v h

theorem execute (i : Nat) (h : live (program p) v (i+1)) :
    let c := (q).sender v
    let u := (q).strobe v i
    (q).reads v i ∧ ∃ d, 0<d ∧
      (∀ n, Move c (Queue.Fast.shape (program p)) (c.row u) n ↔ n=d) ∧
      u+d=(q).strobe v (i+1) ∧ Queue.Binary.State c (CTS.next (current p w i)) (u+d) :=
  (q).advance v h

end Rule30.Copper.Prism

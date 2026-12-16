import Rule30.CouplerChorusTimer

/-! A diagnostic flip at the first crossing leaves both wake-up
times intact, but the receiver rejects at every attempted date.
This includes trials arbitrarily far in the future. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

def Woke (y : Nat → Row) (z : Int) (t : Nat) :=
  y t z=true ∧ ∀v,v<t → y v z=false

def Read (y : Nat → Row) (z s : Int) (δ : Nat) :=
  ∃t,Woke y z t ∧ Hear (y (t+δ)) s

theorem plain (x : Row) (z s : Int) :
    Read (run x) z s 0 ↔ Admits x z s := by rfl

theorem self (x : Row) (s : Int) (δ : Nat) :
    Read (run x) s s δ ↔ Local x s δ := by rfl

theorem rules {y : Nat → Row} {z s : Int} {t δ : Nat} (h : Woke y z t)
    (g : ¬Hear (y (t+δ)) s) : ¬Read y z s δ := by
  rintro ⟨v,e,a⟩
  rcases Nat.lt_trichotomy t v with l|rfl|l
  · exact Bool.false_ne_true ((e.2 _ l).symm.trans h.1)
  · exact g a
  exact Bool.false_ne_true ((h.2 _ l).symm.trans e.1)

variable {P u : Word} {j : Nat}

def clipped (P u : Word) (j t : Nat) :=
  if t<time P u j 0 then run (Current.setup P u) t else
    run (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span P j)))
      (t-time P u j 0)

theorem copy (P u : Word) (j n : Nat) :
    clipped P u j (time P u j n)=Current.cut P u j n := by
  have v : time P u j 0≤time P u j n := by
    apply Nat.mul_le_mul_left
    unfold stamp
    rw [Nat.mul_zero];omega
  rw [clipped,if_neg (by omega)]
  rfl

theorem same (P u : Word) (j t : Nat) (s : Int)
    (l : -1+Current.offset P u+↑t-↑(span P j)<s) :
    clipped P u j t s=run ((Current.encode P).row u) t s := by
  rw [clipped,Current.installed]
  split
  · rfl
  next h =>
    have q : Rightmost (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span P j)))
        (line P u j 0) (pin P u j 0-↑(span P j)) := by
      constructor
      · simp [Queue.Flare.Copy.flip]
      intro i g
      rw [Queue.Flare.Copy.flip,if_neg (by omega)]
    rw [(q.after _).2 _ (by unfold pin;omega),line,←run_add,Nat.add_sub_of_le (by omega)]

theorem intact {s : Int} {t : Nat}
    (w : Wake ((Current.encode P).row u) s t)
    (l : -1+Current.offset P u+↑t-↑(span P j)<s) :
    Woke (clipped P u j) s t := by
  refine ⟨(same _ _ _ _ _ l).trans w.1,fun _ h =>
    (same _ _ _ _ _ (by omega)).trans (w.2 _ h)⟩

theorem disabled (f : Fires P u j false) (h : 67≤j) (n : Nat) :
    let y := clipped P u j
    let s := station P u j n
    ¬Read y (wakeSite P u j n) s 0 ∧ ¬Read y s s (waitTicks P j) := by
  have v := Current.veto f h n _ (Nat.zero_le _)
  rw [run,←copy] at v
  constructor
  · exact rules (intact (raisedAt P u j n) (by unfold wakeSite east;omega)) v
  have a := (Current.geometry _ (Current.enough (P:=P) h)).2.2.1
  have b := Current.enough (P:=P) h
  apply rules (intact (atStation P u j n h) (by unfold station pin;omega))
  rw [Nat.sub_add_cancel (ready P u j n h)]
  exact v

end Rule30.Coupler.Chorus

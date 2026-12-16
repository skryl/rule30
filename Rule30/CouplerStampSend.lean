import Rule30.CouplerStampRank

/-! The same marked low drives 010 at arbitrarily late physical
attempts. Its generated high alternative and the one-site
diagnostic veto both force a different first anomaly. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)
open Current (stamp span hops Hear spanEq slope carried stopped enough date Range place openPin)
open Surge (rank scale)

variable {P u : Word} {j n : Nat} {b : Bool}

def Heard (P u : Word) (j n a : Nat) :=
  Hear (run (line P u j n) a) (station P u j n)

def Report (P u : Word) (j n : Nat) :=
  First (line P u j n) (station P u j n) (26*hops (span (label P u) j)) ∧
    ∀a,a≤span (label P u) j/4 → Heard P u j n a

theorem send (h : 67≤j) (k : 2^(rank j+80+1)∣epoch u+stamp P u j n) :
    Report P u j n := by
  have y := range P u j n 80 k
  have e := enough (P:=label P u) h
  exact ⟨(carried (pinLow ..) y e (Nat.zero_le _)).2,
    fun _ l => (carried (pinLow ..) y e l).1⟩

theorem defer (f : Fires P u j false) (h : 67≤j) (N : Nat) :
    ∃n,N≤n ∧ n<N+2^79 ∧ Report P u j n := by
  obtain ⟨m,v⟩ := date f
  let r := (m+N+2^79-1)/2^79
  have lr : m+N≤2^79*r ∧ 2^79*r<m+N+2^79 := by unfold r;omega
  refine ⟨2^79*r-m,by omega,by omega,send h ?_⟩
  rw [v,Surge.bias,if_neg (by decide),Nat.add_zero,Nat.add_sub_of_le (by omega)]
  refine ⟨r,?_⟩
  rw [←Nat.mul_assoc,scale,←Nat.pow_add,show rank j+80+1=3*j+3+79 by unfold rank;omega,Nat.add_zero]

theorem silence (f : Fires P u j true) (h : 67≤j) (n a : Nat)
    (l : a≤span (label P u) j/4) : ¬Heard P u j n a := by
  obtain ⟨m,v⟩ := date f
  exact stopped (pinLow ..) (fault P u j n (m+n) (v n)) (enough h) l

def cut (P u : Word) (j n : Nat) :=
  run (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span (label P u) j)))
    (time P u j n-time P u j 0)

theorem edit (P u : Word) (j n : Nat) :
    Rightmost (cut P u j n) (line P u j n) (pin P u j n-↑(span (label P u) j)) := by
  have z : Rightmost (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span (label P u) j)))
      (line P u j 0) (pin P u j 0-↑(span (label P u) j)) := by
    constructor
    · simp [Queue.Flare.Copy.flip]
    intro i l
    rw [Queue.Flare.Copy.flip,if_neg (by omega)]
  have v : time P u j 0≤time P u j n := by
    apply Nat.mul_le_mul_left
    unfold stamp
    rw [Nat.mul_zero];omega
  have q := z.after (time P u j n-time P u j 0)
  rw [show run (line P u j 0) (time P u j n-time P u j 0)=line P u j n by
      rw [line,line,←run_add,Nat.add_sub_of_le v],
    show pin P u j 0-↑(span (label P u) j)+↑(time P u j n-time P u j 0:Nat)=
      pin P u j n-↑(span (label P u) j) by unfold pin;omega] at q
  exact q

theorem veto (f : Fires P u j false) (h : 67≤j) (n a : Nat)
    (l : a≤span (label P u) j/4) : ¬Hear (run (cut P u j n) a) (station P u j n) := by
  obtain ⟨m,v⟩ := date f
  have k : 2^(rank j+0+1)∣epoch u+stamp P u j n := by
    rw [v,Surge.bias,if_neg (by decide),Nat.add_zero]
    exact Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (by unfold rank;omega : rank j+0+1≤3*j+3)) _
  have z := range P u j n 0 k
  rw [Nat.add_zero] at z
  have y := edit P u j n
  apply stopped (pinLow P u j n) _ (enough h) l
  exact ⟨by rw [←z _ (Int.le_refl _)];exact y.1,
    fun i e => (y.2 i e).trans (z i (Int.le_of_lt e))⟩

theorem physical {k : Nat} (f : Fires P u j false) (h : 67≤j)
    (g : Queue.Flare.Focus.Path.live (prog P) (Weave.input u) k) (l : j+28≤k) :
    ∃n,stamp P u j n=Surge.age P u k ∧ Report P u j n := by
  obtain ⟨n,e,_⟩ := Surge.carries f g (by omega)
  have v : epoch u+Surge.age P u k=launch (3*k) (Return.atStep P u k) :=
    (Queue.Flare.Focus.Path.reaches g).2
  refine ⟨n,e.symm,send h ?_⟩
  rw [stamp,←e,v]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold rank;omega)) (Queue.aligned ..)

end Rule30.Coupler.Stamp

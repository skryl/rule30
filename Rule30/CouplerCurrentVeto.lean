import Rule30.CouplerCurrentSend

/-! One diagnostic bit flip at the first raw opportunity vetoes
all future auditions of this head. The positive and silent
source executions never make this change. -/
namespace Rule30.Coupler.Current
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
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat}

def cut (P u : Word) (j n : Nat) :=
  run (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span P j)))
    (time P u j n-time P u j 0)

theorem edit (P u : Word) (j n : Nat) :
    Rightmost (cut P u j n) (line P u j n) (pin P u j n-↑(span P j)) := by
  have z : Rightmost (Queue.Flare.Copy.flip (line P u j 0) (pin P u j 0-↑(span P j)))
      (line P u j 0) (pin P u j 0-↑(span P j)) := by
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
    show pin P u j 0-↑(span P j)+↑(time P u j n-time P u j 0:Nat)=
      pin P u j n-↑(span P j) by unfold pin;omega] at q
  exact q

theorem veto (f : Fires P u j false) (h : 67≤j) (n a : Nat)
    (l : a≤span P j/4) : ¬Hear (run (cut P u j n) a) (station P u j n) := by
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

end Rule30.Coupler.Current

import Rule30.CompassQueueFlareResendScan

/-! The data low at tick 20 is rejected with the gate high.
The next low at tick 504 reaches the open gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

variable (n : Nat) (b : Bool)

theorem rest : Port.Rest (board n b) (site n) :=
  ⟨(ready n b).1,(Rounds.packed (top n b) _).trans (by cases b <;> decide)⟩

theorem silent : ¬rings (board n false) :=
  Rounds.silent (ready n false) (top n false) (by decide +kernel)

def g (j : Nat) := decide (j<2)
def d (j : Nat) := decide (j≠1 ∧ j≠45)

private theorem scanTrue : scan g d 0 46 (fuel true)=true := by decide +kernel

theorem ordinary (j : Nat) (e : j≤45) :
    sample (board n true) (site n) j (g j) (d j) := by
  have v := checked (ready n true) (top n true) scanTrue j (by omega)
  rwa [Nat.zero_add] at v

theorem low : Port.firstDouble (board n true) (site n) 45 := by
  refine ⟨(ordinary n 45 (by decide)).2,?_⟩
  intro j hj p
  have x := (ordinary n j (by omega)).2
  have a := x.1.symm.trans p.1
  have b := x.2.symm.trans p.2
  simp only [g,d,decide_eq_false_iff_not] at a b
  omega

theorem contacts (t : Nat) (l : t≤504) :
    (arrival (run (board n true) t) (site n) ↔ t=20 ∨ t=504) ∧
    (Port.pulse (run (board n true) t) (site n) ↔ t=504) := by
  refine ⟨?_,pulse (rest n true) (low n) l⟩
  rw [arrived (rest n true) (low n) l,(ordinary n (t/11) (by omega)).2.2,d,
    decide_eq_false_iff_not]
  omega

theorem missed : arrival (run (board n true) 20) (site n) ∧
    run (board n true) 20 (site n+9)=true ∧
    ¬Port.pulse (run (board n true) 20) (site n) ∧
    Port.Rest (run (board n true) 22) (site n) :=
  ⟨(contacts n 20 (by decide)).1.mpr (.inl rfl),(ordinary n 1 (by decide)).2.1,
    fun p => absurd ((contacts n 20 (by decide)).2.mp p) (by decide),
    (ordinary n 2 (by decide)).1⟩

theorem noInitial : ¬arrival (run (board n false) 20) (site n) := by
  have e : scan (fun _ => true) (fun _ => true) 0 2 (fuel false)=true := by decide +kernel
  have g : run (board n false) 20 (site n+10)=true :=
    (checked (ready n false) (top n false) e 1 (by decide)).2.2
  exact fun p => Bool.false_ne_true (p.2.symm.trans g)

theorem caught : Port.firstPulse (board n true) (site n) 504 :=
  (rest n true).start (j:=45) (low n)

theorem spatial : first (board n true) (535+26*n) :=
  ((rest n true).delay _).mpr ⟨504,caught n,rfl⟩

theorem heartbeat : Column.Heartbeat.breaks (board n true) (534+26*n) := by
  apply Column.Heartbeat.missing (ready n true)
  rw [show 534+26*n+1=535+26*n by omega]
  exact spatial n

theorem pair : Column.initialPair (board n true) (533+26*n) := by
  rw [←Column.Heartbeat.pair_time (ready n true),show 533+26*n+1=534+26*n by omega]
  exact heartbeat n

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

import Rule30.DoubleRelayBobbinTrackWitnessState

/-! The initial-word checks and all intervening generated commands use a single common list of sparse readings, far in advance of each possible singleton marker. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Sparse (Agrees tick)

def last (p : CTS.Program) (g n : Nat) := tick p g (3*n+2)

variable {p : CTS.Program} {g n t : Nat} {w : Word} {C D : Column}

theorem covers (l : w.length≤n) (h : Agrees p g C D n) :
    Locator.Probe.covers p g w C D := by
  intro i v d a b
  have x := h i (by omega)
  simp only [due,Queue.limit,Nat.zero_add,List.length_take,Nat.min_eq_left v]
  rcases show d=1 ∨ d=2 by omega with rfl|rfl
  · exact x.1
  exact x.2

theorem window (e : ∀j≤last p g n,C j=D j) : Agrees p g C D n := by
  intro i a
  have b : tick p g (3*i+2)≤last p g n := by
    rcases Nat.lt_or_eq_of_le a with m|rfl
    · exact Nat.le_of_lt (Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _)
    exact Nat.le_refl _
  exact ⟨e _ (Nat.le_trans (Nat.le_of_lt (Retry.Sparse.ordered p g i).1) b),e _ b⟩

theorem before (a : Origin.Appears p w Origin.singleton n t)
    (l : w.length≤n) (h : g≤(Queue.panel p).P) :
    1000000*last p g n<t := by
  have d := Origin.date_iff.mp a
  have z := (Queue.Diagonal.budget p (3*n+2)).2
  have e := Nat.mul_le_mul_left (Queue.panel p).P (Queue.range 0 w).2
  have b : 2^(Queue.limit 0 w)≤8^n := by
    rw [Queue.limit,Nat.zero_add,Nat.pow_mul,show (2:Nat)^3=8 by decide]
    exact Nat.pow_le_pow_right (by decide) l
  have m := Nat.mul_le_mul_left (Queue.panel p).P b
  have c : 1≤2^(Queue.limit 0 w) := Nat.two_pow_pos _
  have u := Nat.mul_le_mul_left (Queue.panel p).P c
  have y : 0<(Queue.panel p).P := (Queue.panel p).e.positive _
  rw [Nat.mul_one] at u
  rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by decide,
    ←Nat.mul_assoc (Queue.panel p).P,show (2:Nat)^2=4 by decide] at z
  rw [Queue.stamp,Origin.age,show Queue.body Origin.singleton+1=9586983 by decide,
    ←Nat.mul_assoc] at d
  unfold last tick
  omega

end Rule30.DoubleRelay.Bobbin.Track.Witness

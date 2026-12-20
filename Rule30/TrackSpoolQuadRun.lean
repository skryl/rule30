import Rule30.TrackSpoolQuadLate

/-! One periodic-exterior Rule 30 orbit and one strictly increasing
observation schedule, through both post-substitution turns. The
observation bound depends only on the original word length. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (full factor)
set_option Elab.async false
set_option maxHeartbeats 1800000

def exponent (P : Word) (h t i : Nat) := span (radius P) h t+i
def stamp (P : Word) (h t i : Nat) := date (exponent P h t i)
def time (P : Word) (h t i : Nat) := stamp P h t i+if i/2≤h+2 then 4 else 0
def display (P : Word) (x : Row) (z : Int) (h t i : Nat) : Switch.Config P :=
  let k := i/2
  let y := Cross.odd i
  let s := stamp P h t i
  if k≤h+1 then before P x s z h t k y else
  if k=h+2 then expanded P x s z t y else reused P x s z h t (decide (k=h+4)) y

def seed (P : Word) (z : Int) (w : Word) :=
  board P z (radius P) (factor w.length).1 (factor w.length).2 w
def clock (P : Word) (n i : Nat) :=
  if n=0 then date i+4 else time P (factor n).1 (factor n).2 i
def observe (P : Word) (x : Row) (z : Int) (n i : Nat) : Switch.Config P :=
  if n=0 then ⟨Weave.slot (constant x (date i) z false),[]⟩
  else display P x z (factor n).1 (factor n).2 i
def limit (n : Nat) := 2*(factor n).1+9

variable {P w : Word} {h t i : Nat}

theorem ordered (P : Word) (n i : Nat) : clock P n i<clock P n (i+1) := by
  have step (e : Nat) : date e+4<date (e+1) := by
    have := Nat.two_pow_pos e
    unfold date Cross.time;rw [Nat.pow_succ];omega
  rw [clock,clock]
  by_cases e : n=0
  · rw [if_pos e,if_pos e];have := step i;omega
  rw [if_neg e,if_neg e,time,time,stamp,stamp]
  have g := step (exponent P (factor n).1 (factor n).2 i)
  rw [show exponent P (factor n).1 (factor n).2 (i+1)=
    exponent P (factor n).1 (factor n).2 i+1 by unfold exponent;omega]
  split <;> split <;> omega

theorem all (z : Int) (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t)
    (u : i≤2*h+9) :
    display P (run (board P z (radius P) h t w) (time P h t i)) z h t i=
      Code.epoch (Switch.source P w) i := by
  have g := live (r:=radius P) (h:=h) (t:=t) (e:=exponent P h t i) P z w
    (by unfold exponent;omega)
  have f : 2*(i/2)+(Cross.odd i).toNat=i := by
    unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega
  simp only [display,time]
  by_cases b : i/2≤h+1
  · rw [if_pos b,if_pos (by omega)]
    exact (plain g a (exterior _ _ _ _ _ _) l b _).trans (congrArg (Code.epoch _) f)
  rw [if_neg b]
  by_cases k : i/2=h+2
  · rw [if_pos k,if_pos (by omega)]
    rw [k] at f
    exact (substitution g a (exterior _ _ _ _ _ _) l _).trans (congrArg (Code.epoch _) f)
  rw [if_neg k,if_neg (by omega),Nat.add_zero]
  have j : i/2=h+3+(decide (i/2=h+4)).toNat := by
    by_cases v : i/2=h+4 <;> simp [v] <;> omega
  rw [j] at f
  exact (dependent g a e l _ _).trans (congrArg (Code.epoch _) f)

theorem actual (z : Int) (a : P≠[]) (e : P.length%2=0) (w : Word)
    (u : i≤limit w.length) :
    observe P (run (seed P z w) (clock P w.length i)) z w.length i=
      iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i) := by
  rw [Code.source,observe,clock,seed]
  by_cases b : w.length=0
  · rw [if_pos b,if_pos b,stable (exterior _ _ _ _ _ _)]
    obtain rfl := List.length_eq_zero_iff.mp b
    rw [Switch.blank];rfl
  rw [if_neg b,if_neg b]
  exact all z a e (Switch.shape (by omega)) u

end Rule30.TrackSpool.Quad

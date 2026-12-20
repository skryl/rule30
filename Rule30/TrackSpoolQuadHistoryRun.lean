import Rule30.TrackSpoolQuadHistoryRead

/-! The three distinct return offsets give full observations
through the second post-substitution Y script. -/
namespace Rule30.TrackSpool.Quad.History
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (full factor)
set_option Elab.async false
set_option maxHeartbeats 1600000

def time (P : Word) (h t i : Nat) :=
  stamp P h t i+if i/2≤h+2 then 6 else if i/2=h+3 then 1 else 0
def display (P : Word) (x : Row) (z : Int) (h t i : Nat) : Switch.Config P :=
  let k := i/2
  let y := Cross.odd i
  let s := stamp P h t i
  if k≤h+2 then earlyRead P x s z h t k y else
  if k=h+3 then midRead P x s z h t y else reused P x s z h t true y
def clock (P : Word) (n i : Nat) :=
  if n=0 then date i+6 else time P (factor n).1 (factor n).2 i
def observe (P : Word) (x : Row) (z : Int) (n i : Nat) : Switch.Config P :=
  if n=0 then ⟨Weave.slot (constant x (date i) z false),[]⟩
  else display P x z (factor n).1 (factor n).2 i

variable {P w : Word} {h t i : Nat}

theorem interval (P : Word) (h t i : Nat) :
    stamp P h t i+6<stamp P h t (i+1) := by
  rw [stamp,stamp,show exponent P h t (i+1)=exponent P h t i+1 by unfold exponent;omega]
  have := Nat.two_pow_pos (exponent P h t i)
  unfold date Cross.time;rw [Nat.pow_succ];omega

theorem ordered (P : Word) (n i : Nat) : clock P n i<clock P n (i+1) := by
  rw [clock,clock]
  by_cases e : n=0
  · rw [if_pos e,if_pos e]
    have := Nat.two_pow_pos i
    unfold date Cross.time;rw [Nat.pow_succ];omega
  rw [if_neg e,if_neg e,time,time]
  have g := interval P (factor n).1 (factor n).2 i
  repeat' first | split | omega

theorem all (z : Int) (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t)
    (u : i≤2*h+9) :
    display P (run (board P z (radius P) h t w) (time P h t i)) z h t i=
      Code.epoch (Switch.source P w) i := by
  have g := live (r:=radius P) (h:=h) (t:=t) (e:=exponent P h t i) P z w
    (by unfold exponent;omega)
  have f : 2*(i/2)+(Cross.odd i).toNat=i := by
    unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega
  simp only [display,time]
  by_cases b : i/2≤h+2
  · rw [if_pos b,if_pos b]
    exact (initialStage g a (exterior _ _ _ _ _ _) l b _).trans (congrArg (Code.epoch _) f)
  rw [if_neg b,if_neg b]
  by_cases k : i/2=h+3
  · rw [if_pos k,if_pos k]
    rw [k] at f
    exact (middle g a e l _).trans (congrArg (Code.epoch _) f)
  rw [if_neg k,if_neg k,Nat.add_zero]
  rw [show i/2=h+3+true.toNat by simp;omega] at f
  exact (dependent g a e l true _).trans (congrArg (Code.epoch _) f)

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

end Rule30.TrackSpool.Quad.History

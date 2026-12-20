import Rule30.TrackSpoolSwitchLate

/-! One common row and an increasing schedule, for every literal
input of the eight-rule program. The dates and sites use the
initial dimensions alone. The final Y reads the phase selected
by the physical parity panel. These are scheduled observations,
with no assertion that this parity is a halting test. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000

def exponent (P : Word) (h t i : Nat) := span (radius P) h t+i
def stamp (P : Word) (h t i : Nat) := Cross.time (exponent P h t i)
def date (P : Word) (h t i : Nat) :=
  stamp P h t i + if i/2≤h+2 then 1 else 0
def display (P : Word) (x : Row) (z : Int) (h t i : Nat) : Config P :=
  let k := i/2
  let y := Cross.odd i
  let s := stamp P h t i
  if k≤h+1 then before P x s z h t k y else
  if k=h+2 then expanded P x s z t y else reused P x s z t y

def factor (n : Nat) : Nat × Nat :=
  if l : 0<n ∧ n%2=0 then
    let u := factor (n/2)
    (u.1+1,u.2)
  else (0,n/2)
termination_by n
decreasing_by omega

def seed (P : Word) (z : Int) (w : Word) :=
  board z (radius P) (factor w.length).1 (factor w.length).2 w
def clock (P : Word) (n i : Nat) :=
  if n=0 then Cross.time i+1 else date P (factor n).1 (factor n).2 i
def observe (P : Word) (x : Row) (z : Int) (n i : Nat) : Config P :=
  if n=0 then ⟨Weave.slot (constant x (Cross.time i) z 0 false),[]⟩
  else display P x z (factor n).1 (factor n).2 i
def limit (n : Nat) := 2*(factor n).1+7

variable {P w : Word} {h t i j n : Nat}

theorem shape (l : 0<n) : n=full (factor n).1 (factor n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [factor]
    split
    · rename_i e
      have y := ih (n/2) (by omega) (by omega)
      dsimp only
      rw [full,Nat.pow_succ',Nat.mul_assoc,←full,←y];omega
    dsimp only
    rw [full,Nat.pow_zero,Nat.one_mul];omega

theorem ordered (P : Word) (n i : Nat) : clock P n i<clock P n (i+1) := by
  have step (e : Nat) : Cross.time e+1<Cross.time (e+1) := by
    have := Nat.two_pow_pos e
    unfold Cross.time;rw [Nat.pow_succ];omega
  rw [clock,clock]
  by_cases e : n=0
  · rw [if_pos e,if_pos e];have := step i;omega
  rw [if_neg e,if_neg e,date,date,stamp,stamp]
  have g := step (exponent P (factor n).1 (factor n).2 i)
  rw [show exponent P (factor n).1 (factor n).2 (i+1)=
    exponent P (factor n).1 (factor n).2 i+1 by unfold exponent;omega]
  split <;> split <;> omega

theorem all (z : Int) (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t)
    (u : i≤2*h+7) :
    display P (run (board z (radius P) h t w) (date P h t i)) z h t i=
      Code.epoch (source P w) i := by
  have g := live (r:=radius P) (h:=h) (t:=t) (e:=exponent P h t i) z w
    (by unfold exponent;omega)
  have f : 2*(i/2)+(Cross.odd i).toNat=i := by
    unfold Cross.odd;by_cases q : i%2=1 <;> simp [q] <;> omega
  simp only [display,date]
  by_cases b : i/2≤h+1
  · rw [if_pos b,if_pos (by omega)]
    exact (plain g a (east _ _ _ _ _) l b _).trans (congrArg (Code.epoch _) f)
  rw [if_neg b]
  by_cases k : i/2=h+2
  · rw [if_pos k,if_pos (by omega)]
    rw [k] at f
    exact (substitution g a (east _ _ _ _ _) l _).trans (congrArg (Code.epoch _) f)
  rw [if_neg k,if_neg (by omega),Nat.add_zero]
  rw [show i/2=h+3 by omega] at f
  exact (dependent g a e l _).trans (congrArg (Code.epoch _) f)

theorem blank (P : Word) (i : Nat) : Code.epoch (source P []) i=source P [] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Code.epoch,ih];rfl

theorem actual (z : Int) (a : P≠[]) (e : P.length%2=0) (w : Word)
    (u : i≤limit w.length) :
    observe P (run (seed P z w) (clock P w.length i)) z w.length i=
      iterateSource CTS.next (source P w) (Code.elapsed (source P w) i) := by
  rw [Code.source,observe,clock,seed]
  by_cases b : w.length=0
  · rw [if_pos b,if_pos b,stable (east _ _ _ _ _)]
    obtain rfl := List.length_eq_zero_iff.mp b
    rw [blank];rfl
  rw [if_neg b,if_neg b]
  exact all z a e (shape (by omega)) u

end Rule30.TrackSpool.Switch

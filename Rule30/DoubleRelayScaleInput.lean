import Rule30.DoubleRelayScaleView

/-!
Doubling only the surplus reserves the second group of slots.
Neither operand order nor the starting instruction affects the
total stored height, which is twice the larger input.
-/
namespace Rule30.Two.RelayScale
open Feedback (input args args_input)
open Feedback.Wall

def expand (w : List Bool) :=
  let (x,y,g) := args w
  input (up x y) (up y x) g

def pre (e : Encoding) (f : List Bool → List Bool) : Encoding :=
  ⟨e.left,e.right,e.start ∘ f,e.data ∘ f⟩

theorem pre_row (e : Encoding) (f : List Bool → List Bool) (w : List Bool) :
    (pre e f).row w=e.row (f w) := rfl

def encoding : Encoding := pre Ferry.encoding expand

def install (x y : Nat) (g : Bool) := Ferry.install (up x y) (up y x) g
def extent (x y : Nat) := Ferry.extent (up x y) (up y x)
def padding (x y : Nat) := Ferry.padding (up x y) (up y x)
def slots (x y : Nat) := max (up x y) (up y x)

theorem total (x y : Nat) : up x y+up y x=2*max x y := by unfold up;omega
theorem duration (x y : Nat) : slots x y=max x y+(max x y-min x y) := by unfold slots up;omega

theorem launch (x y : Nat) (g : Bool) : encoding.row (input x y g)=install x y g := by
  rw [encoding,pre_row,expand,args_input]
  exact Ferry.launch _ _ _

theorem init (x y : Nat) (g : Bool) :
    simulation.Rel ((Task.pair x y).source g) (encoding.row (input x y g)) := by
  rw [launch]
  exact View.start (j:=.pair x y) (Ferry.compiled _ _ _)

theorem correct (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Task.pair x y).source g) ↔
      detector.eventually (encoding.row (input x y g)) := simulation.correct (init x y g)

theorem pulse (x y : Nat) (g : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input x y g)) t) ↔
      t=13*extent x y+4 ∧ (x<y ∨ x=y ∧ g=decide (x%2=1)) := by
  rw [encoding,pre_row,expand,args_input]
  dsimp only
  rw [Ferry.pulse]
  apply and_congr Iff.rfl
  unfold up
  cases g <;> simp <;> omega

theorem classification (x y : Nat) (g : Bool) :
    Halts (Two.step program) (stopped program) ((Task.pair x y).source g) ↔
      x<y ∨ x=y ∧ g=decide (x%2=1) := by
  simp only [correct,Detector.eventually,pulse,exists_eq_left]

def phase (x y k : Nat) : Task :=
  if k≤min x y then .pair (x-k) (y-k)
  else if k≤max x y then .send (max x y-k) (k-min x y-1)
  else .scale (slots x y-k) (k-max x y-1)

theorem physical (x y k : Nat) (l : k≤slots x y) :
    Ferry.job (up x y) (up y x) k=(phase x y k).raw := by
  unfold Ferry.job phase
  rw [show min (up x y) (up y x)=min x y by unfold up;omega]
  unfold slots up at *
  split
  · rw [Task.raw];unfold up;congr 1 <;> omega
  split <;> rw [Task.raw] <;> congr 1 <;> omega

theorem direction (x y k : Nat) (g : Bool) :
    Choice.pointer (up x y) (up y x) g k=Choice.pointer x y g k := by
  simp only [Choice.pointer,show min (up x y) (up y x)=min x y by unfold up;omega,
    show (up y x<up x y ↔ y<x) by unfold up;omega]

end Rule30.Two.RelayScale

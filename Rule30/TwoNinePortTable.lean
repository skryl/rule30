import Rule30.TwoNinePortPeriod
import Rule30.TwoNineLibrary

/-! Every sequence of maps on the two trits uses the same reading dates
and positions. An eventually repeating stream has one finite encoding. -/
namespace Rule30.Two.Feedback.Nine.Port
open Recurrent Control Packet Plan.Packed Routing.Op
set_option Elab.async false


open Device (Stream)
abbrev Program := Nat → State → State

def relabel (s : State) := state (low s) (high s)
def schedule (f : Program) : Stream where
  op i := Device.map (fun s => relabel (f i (unpack s)))
  progress i := by rw [Device.cost_map];decide

def eval (f : Program) (s : State) : Nat → State
  | 0 => s
  | n+1 => f n (eval f s n)

def date (i : Nat) := 39+5031*i
def site (i : Nat) : Int := -18-2322*i
def measure (z : Row) (i : Nat) :=
  unpack (Nine.read (fun j => run z (date i) (j+site i)))

theorem timing (f : Program) (i : Nat) : clock (schedule f) i=3+387*i := by
  have g : (schedule f).clock i=387*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Device.Stream.clock,ih,Nat.mul_succ]
      exact congrArg (Nat.add (387*i)) (Device.cost_map (fun s => relabel (f i (unpack s))))
  rw [clock,g]

theorem action (f : Program) (s : State) (i : Nat) :
    unpack ((schedule f).state s i)=eval f (unpack s) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Device.Stream.state,eval]
    simp only [schedule,Device.apply_map,relabel,recover,pair_low_high] at ih ⊢
    rw [ih]

theorem read (f : Program) (x y : Trit) (i : Nat) :
    measure (input (schedule f) x y) i=eval f (pair x y) i := by
  have h := observe (schedule f) x y i
  rw [timing] at h
  have a := action f (state x y) i
  rw [recover] at a
  rw [←a,←h,measure]
  have k : date i=13*(3+387*i) := by unfold date;omega
  rw [k]
  congr 2
  funext j
  congr 1
  unfold site
  omega

theorem repeats (f : Program) {n r : Nat} (pos : 0<r)
    (rep : ∀ i,n≤i → f (i+r)=f i) : (schedule f).Repeats n r := by
  refine ⟨pos,?_⟩
  intro i l
  simp only [schedule,rep i l]

theorem finite (f : Program) {n r : Nat} (pos : 0<r)
    (rep : ∀ i,n≤i → f (i+r)=f i) (x y : Trit) (i : Nat) :
    measure ((compile (schedule f) n r).row (pairBits x y)) i=eval f (pair x y) i := by
  rw [encoded (repeats f pos rep),read]

end Rule30.Two.Feedback.Nine.Port

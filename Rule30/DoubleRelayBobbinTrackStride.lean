import Rule30.DoubleRelayBobbinTrackThree

/-! Every excess command at the end of a complete sweep comes in a fixed multiple of the payload length minus one. The phase contributes one bit of potential. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Stride
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones mass)
set_option Elab.async false
variable {P w : Word} {s : State} {j k n : Nat}

/-- Unspent work, measured in raw commands at the unit payload length. -/
def reserve (s : State) := 20 * mass s.1 s.2.length

/-- Long outputs count once on every write, and five more times if selected. -/
def charge (s : State) :=
  if s.1 then 5 * ones (thin s.2.tail) + ones s.2 else 0

def tally (P : Word) (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => tally P s k + charge ((machine P).state s k)

theorem expanded (h : 0<P.length) (w : Word) :
    (w.flatMap (emit P)).length=w.length+(P.length-1)*ones w := by
  induction w with
  | nil => simp [ones]
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    cases b <;> simp [emit,ones,Nat.mul_succ] <;> omega

theorem balanced (h : 0<P.length) (s : State) :
    Weave.cost (machine P).compile s + reserve ((machine P).turn s) =
      reserve s + 8*(P.length-1)*charge s := by
  obtain ⟨p,w⟩ := s
  rw [Timing.sweep_cost _ _ _ h]
  cases p
  · rw [halve]
    simp only [reserve,mass,charge,Bool.false_eq_true,if_false,Nat.mul_zero,thin_length]
    by_cases b : w.length%2=1 <;> simp [b] <;> omega
  by_cases z : w=[]
  · subst w; rfl
  have e := List.length_pos_iff.mpr z
  rw [substitute]
  simp only [reserve,mass,charge,if_true,expanded h,thin_length,List.length_tail,Nat.mul_add,
    Nat.mul_assoc,←Nat.mul_assoc (P.length-1) 5,Nat.mul_comm (P.length-1) 5]
  by_cases b : w.length%2=0 <;> simp [b,Nat.mul_assoc] <;> omega

theorem conservation (h : 0<P.length) (s : State) (k : Nat) :
    Weave.clock (machine P).compile s k + reserve ((machine P).state s k) =
      reserve s + 8*(P.length-1)*tally P s k := by
  induction k with
  | zero => simp [Weave.clock,Weave.Machine.state,tally]
  | succ k ih =>
    rw [Weave.clock,Weave.Machine.simulated,Weave.Machine.state,Nat.add_assoc,balanced h,
      ←Nat.add_assoc,ih,tally,Nat.mul_add,Nat.add_assoc]

theorem paid (h : 0<P.length) (e : ((machine P).state s k).2=[]) :
    Weave.clock (machine P).compile s k = reserve s + 8*(P.length-1)*tally P s k := by
  have a : reserve ((machine P).state s k)=0 := by simp [reserve,e,mass]
  simpa only [a,Nat.add_zero] using conservation h s k

end Rule30.DoubleRelay.Bobbin.Track.Stride

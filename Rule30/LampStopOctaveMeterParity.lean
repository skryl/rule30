import Rule30.LampStopOctaveMeterStreamBank

/-!
A second interpretation uses the moving bit as the low-order digit
of a signed integer, with the upper part encoded by timing. The two
adjacent exchanges are reversible on every integer. A comparison
rounds down to the odd representative of the same pair. Positivity
is invariant under this change of interpretation.
-/
namespace Rule30.LampStop.Octave.Meter.Parity
open Stream (Event jobs level)
open HiddenFollow.Phase

def pack (x : Int) (d : Bool) := 2*x-↑d.toNat
def bit (z : Int) := decide (z%2=1)
def high (z : Int) := (z+1)/2
def read (e : Event) (z : Int) := e.job.act.apply (bit z)
def step (e : Event) (z : Int) :=
  z+↑(bit z).toNat-↑(read e z).toNat+2*e.job.amount (read e z)

def eval (z : Int) (u : List Event) := u.foldl (fun x e => step e x) z

theorem digit (x : Int) (d : Bool) : bit (pack x d)=d := by
  cases d <;> simp [pack,bit] <;> omega

theorem upper (x : Int) (d : Bool) : high (pack x d)=x := by
  cases d <;> simp [pack,high] <;> omega

theorem unpack (z : Int) : pack (high z) (bit z)=z := by
  unfold pack high bit
  by_cases h : z%2=1
  · rw [decide_eq_true h,Bool.toNat_true];omega
  rw [decide_eq_false h,Bool.toNat_false];omega

theorem positive (x : Int) (d : Bool) : 0<pack x d ↔ 0<x := by
  cases d <;> simp [pack] <;> omega

theorem acts (x : Int) (d : Bool) (e : Event) :
    step e (pack x d)=pack (x+e.job.effect d) (e.job.act.apply d) := by
  rw [step,read,digit,pack,pack,Job.effect]
  omega

theorem join (z : Int) (u v : List Event) : eval z (u++v)=eval (eval z u) v :=
  List.foldl_append

theorem computed (x : Int) (d : Bool) (u : List Event) :
    eval (pack x d) u=pack (x+change d (jobs u)) (state d (jobs u)) := by
  induction u generalizing x d with
  | nil => simp [eval,jobs,state,change]
  | cons e u ih =>
    rw [show eval (pack x d) (e::u)=eval (step e (pack x d)) u by rfl,acts,ih,
      show jobs (e::u)=e.job::jobs u by rfl,change,state,Int.add_assoc]

theorem figures (x : Int) (d : Bool) (u : List Event) :
    bit (eval (pack x d) u)=state d (jobs u) ∧
    high (eval (pack x d) u)=x+change d (jobs u) := by
  rw [computed,digit,upper]
  exact ⟨rfl,rfl⟩

def evenSwap : Event := .work ⟨.invert,true⟩
def oddSwap : Event := .work ⟨.invert,false⟩
def roundUp : Event := .work ⟨.zero,false⟩
def roundDown : Event := .work ⟨.one,false⟩

theorem rules (z : Int) :
    step evenSwap z=(if bit z then z-1 else z+1) ∧
    step oddSwap z=(if bit z then z+1 else z-1) ∧
    step roundUp z=(if bit z then z+1 else z) ∧
    step roundDown z=(if bit z then z else z-1) ∧
    step .check z=step roundDown z := by
  cases e : bit z <;>
    simp [step,read,oddSwap,evenSwap,roundUp,roundDown,e,Event.job,Job.amount,Unary.Op.apply] <;>
    omega

theorem swaps (z : Int) :
    step evenSwap (step evenSwap z)=z ∧ step oddSwap (step oddSwap z)=z := by
  rw [←unpack z,acts,acts,acts,acts]
  cases bit z <;>
    simp [evenSwap,oddSwap,pack,Event.job,Job.effect,Job.amount,Unary.Op.apply] <;> omega

def up (n : Nat) := List.flatten (List.replicate n [evenSwap,oddSwap])
def down (n : Nat) := List.flatten (List.replicate n [oddSwap,evenSwap])

theorem walk (x : Int) (d : Bool) (n : Nat) :
    eval (pack x d) (up n)=pack (if d then x-↑n else x+↑n) d ∧
    eval (pack x d) (down n)=pack (if d then x+↑n else x-↑n) d := by
  induction n generalizing x with
  | zero => simp [up,down,eval]
  | succ n ih =>
    rw [show up (n+1)=[evenSwap,oddSwap]++up n by rw [up,up,List.replicate_succ];rfl,
      show down (n+1)=[oddSwap,evenSwap]++down n by rw [down,down,List.replicate_succ];rfl,
      join,join,show ∀z,eval z [evenSwap,oddSwap]=step oddSwap (step evenSwap z) by intro;rfl,
      show ∀z,eval z [oddSwap,evenSwap]=step evenSwap (step oddSwap z) by intro;rfl,
      acts,acts,acts,acts]
    cases d <;>
      simp only [evenSwap,oddSwap,Event.job,Job.effect,Job.amount,Unary.Op.apply,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at ih ⊢ <;>
      rw [(ih _).1,(ih _).2] <;> unfold pack <;> omega

end Rule30.LampStop.Octave.Meter.Parity

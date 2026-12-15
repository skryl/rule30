import Rule30.TwoReachDwellEnable

/-!
Each operand-incompatible clause is replaced by low commands, keeping
the same duration. The low action has order five, and a pair of high
commands cancels. Even padding therefore makes every slot transparent
when disabled. Every stage ends with five low commands.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (Label State Table)
open Barrington (Cycle Pin Script runPins)
open Barrington.Uniform (Atom values)
open Feedback.Five (eval compose)
variable {m : Nat}

inductive Tag where
  | check (n : Nat) (q : Label n) (w : Paths.Path n) (pin : Pin Atom)

def read (p : Table m) (s : State m) : Pin Tag → Bool
  | .ask (.check n q w pin) => enabled s n q w && Barrington.read (values p s) pin
  | _ => false

def pad (n : Nat) := 2*((2*n)%5)

def slot (n : Nat) (q : Label n) (w : Paths.Path n) : Script Tag :=
  let u := Global.clause n q w .a
  (u ++ List.replicate (pad u.length) (Pin.high (α:=Atom))).map fun pin => Pin.ask (Tag.check n q w pin)

def body (t : Nat) : Script Tag :=
  (List.range (t+1)).flatMap fun n =>
    (Paths.labels n).flatMap fun q =>
      (Global.batchAt t n q).flatMap (slot n q)

def stages : Flow.Stages Tag := fun t => body t ++ [.low,.low,.low]

theorem rotate (z : Feedback.Five.State) (n : Nat) (e : n%5=0) :
    eval (List.replicate n false) z=z := by
  have a (s : Feedback.Five.State) : eval (List.replicate 5 false) s=s := by decide +revert +kernel
  have h (k : Nat) : eval (List.replicate (5*k) false) z=z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Feedback.Five.Serial.repeat_add,compose,ih,a]
  rw [← show 5*(n/5)=n by omega]
  exact h _

private theorem cancel (n : Nat) (z : Feedback.Five.State) :
    eval (List.replicate (2*n) true) z=z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,
      Feedback.Five.eval,Feedback.Five.eval]
    have g : Feedback.Five.act true (Feedback.Five.act true z)=z := by clear ih n;decide +revert +kernel
    rw [g,ih]

variable (p : Table m) (s : State m)

structure Simulation (u : Script Tag) (v : Script Atom) : Prop where
  same : ∀ z, eval (u.map (read p s)) z=runPins (values p s) v z
  aligned : u.length%5=0
  cost : u.length≤5*v.length

private theorem join {a c : Script Tag} {b d : Script Atom}
    (x : Simulation p s a b) (y : Simulation p s c d) :
    Simulation p s (a++c) (b++d) := by
  refine ⟨fun z => ?_,?_,?_⟩
  · rw [List.map_append,compose,Barrington.join,x.same,y.same]
  · rw [List.length_append];have := x.aligned;have := y.aligned;omega
  rw [List.length_append,List.length_append];have := x.cost;have := y.cost;omega

private theorem collect {α : Type} (u : List α) (f : α → Script Tag) (g : α → Script Atom)
    (h : ∀ a, Simulation p s (f a) (g a)) :
    Simulation p s (u.flatMap f) (u.flatMap g) := by
  induction u with
  | nil => exact ⟨fun _ => rfl,rfl,Nat.le_refl _⟩
  | cons a u ih => exact join p s (h a) ih

theorem slot_ok (n : Nat) (q : Label n) (w : Paths.Path n) :
    Simulation p s (slot n q w) (Global.clause n q w .a) := by
  let u := Global.clause n q w .a
  have mult : (u.length+pad u.length)%5=0 := by unfold pad;omega
  refine ⟨fun z => ?_,?_,?_⟩
  · by_cases h : enabled s n q w=true
    · simp only [slot,List.map_map,Function.comp_def,read,h,Bool.true_and,
        List.map_append,List.map_replicate,Barrington.read,compose,pad,cancel]
      rfl
    have f : Global.flag (values p s) n q w=false := by
      exact Bool.eq_false_iff.mpr fun e => h (required p s e)
    simp only [slot,List.map_map,Function.comp_def,read,Bool.eq_false_iff.mpr h,
      Bool.false_and,List.map_const',List.length_append,List.length_replicate]
    rw [rotate _ _ mult,Global.clause,Barrington.correct,Bool.xor_false,
      ← Global.flag,f]
    rfl
  · simpa only [slot,List.length_map,List.length_append,List.length_replicate] using mult
  simp only [slot,List.length_map,List.length_append,List.length_replicate,pad]
  omega

theorem body_ok (t : Nat) : Simulation p s (body t) (Global.stages t) := by
  unfold body Global.stages Global.stage Global.table Global.group Unique.choose
  exact collect p s _ _ _ fun n => collect p s _ _ _ fun q =>
    collect p s _ _ _ (slot_ok p s n q)

theorem stage_ok (t : Nat) :
    Simulation p s (stages t++Flow.mark) (Global.stages t++Flow.mark) := by
  rw [stages,List.append_assoc]
  apply join p s (body_ok p s t)
  refine ⟨fun z => ?_,rfl,by decide⟩
  rw [Flow.identity]
  exact rotate _ 5 rfl

theorem simulation (t : Nat) :
    Simulation p s (Flow.series stages t) (Flow.series Global.stages t) := by
  induction t with
  | zero => exact stage_ok p s 0
  | succ t ih =>
    rw [Flow.series,Flow.series,List.append_assoc,List.append_assoc]
    exact join p s ih (stage_ok p s (t+1))

theorem multiple (t : Nat) : Flow.count stages t%5=0 :=
  (simulation (m:=0) (fun _ => .halt) ⟨0,0,0⟩ t).aligned

theorem size (t : Nat) : Flow.count stages t≤5*((t+1)*(t+1)+2*(t+1)) :=
  Nat.le_trans (simulation (m:=0) (fun _ => .halt) ⟨0,0,0⟩ t).cost
    (Nat.mul_le_mul_left _ (Global.size t))

end Rule30.Two.Reach.First.Resident

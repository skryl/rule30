import Rule30.CompassBellApertureSevenHarborCheck

namespace Rule30.Watched.Control.Seven.Edge.Ask
open Store

def states (b : Bool) : List Nat :=
  Harbor.codes b ++ if b then [874,1002,3050,3178,4074] else []

def accept (b : Bool) (x : Nat) := x%2^12∈states b
def word (a : Bool) : List Bool :=
  if a then false::List.replicate 29 true
  else false::true::false::List.replicate 12 true

def transition (a b : Bool) := a || !b

def save (x : Nat) (q : Nat × List Nat) : Nat × List Nat :=
  if q.1.testBit x then q else (q.1 ||| 2^x,x::q.2)

def gather : List Nat → Nat × List Nat
  | [] => (0,[])
  | x::xs => save x (gather xs)

theorem kept (x : Nat) (s : List Nat) :
    (x∈s → x∈(gather s).2) ∧ ((gather s).1.testBit x=true → x∈(gather s).2) := by
  induction s with
  | nil => simp [gather]
  | cons y ys ih =>
    rw [gather,save]
    split
    · rename_i h
      refine ⟨?_,ih.2⟩
      intro u
      rcases List.mem_cons.mp u with rfl|p
      · exact ih.2 h
      exact ih.1 p
    simp only [List.mem_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · exact fun h => Or.imp_right ih.1 h
    rintro (h|⟨rfl,_⟩)
    · exact Or.inr (ih.2 h)
    exact Or.inl rfl

def expand (c : Bool) (s : List Nat) :=
  (gather (s.flatMap (fun i => [tick c i%2^12,tick c (i+2^12)%2^12]))).2

theorem covered {x : Nat} {s : List Nat} (h : x%2^12∈s) (c : Bool) :
    tick c x%2^12∈expand c s := by
  apply (kept _ _).1
  apply List.mem_flatMap.mpr
  refine ⟨_,h,?_⟩
  have a := Nat.mod_add_div (x%(2^12*2)) (2^12)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at a
  rw [((initial x (12+1)).tick c).clip,Nat.pow_succ,←a]
  rcases (show x/2^12%2=0 ∨ x/2^12%2=1 by omega) with u|u <;> simp [u]

def inspect (a b : Bool) (t x : Nat) :=
  if t=9 then
    if a && b then x%8 == 6 else !x.testBit 2
  else if t=24 then !x.testBit 2 else true

def verify (a b : Bool) : Nat → List Bool → List Nat → Bool
  | _,[],s => s.all (fun z => (states (transition a b)).contains z)
  | t,c::cs,s => s.all (fun z => (c || !z.testBit 0) && inspect a b t z) &&
      verify a b (t+1) cs (expand c s)

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

private theorem trial_false_false :
    verify false false 0 (word false) (states false)=true := by decide +kernel

private theorem trial_false_true :
    verify false true 0 (word false) (states true)=true := by decide +kernel

private theorem trial_true_false :
    verify true false 0 (word true) (states false)=true := by decide +kernel

private theorem trial_true_true :
    verify true true 0 (word true) (states true)=true := by decide +kernel

theorem trial (a b : Bool) : verify a b 0 (word a) (states b)=true := by
  cases a <;> cases b
  · exact trial_false_false
  · exact trial_false_true
  · exact trial_true_false
  exact trial_true_true

end Rule30.Watched.Control.Seven.Edge.Ask

import Rule30.ComplexityReach

/-! One address calculation for a raw edge pin. It chooses a midpoint,
then takes only one of the two subproblems. It has no graph argument. -/
namespace Rule30.Complexity.Uniform.Reach
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {k d : Nat}

structure Turn where
  high : Bool
  mode : Mode
  offset : Nat

def turn (d : Nat) (disj : Bool) (m : Mode) (i : Nat) : Turn :=
  let e := get (if disj then m else (get m).dual)
  let follow := fun s => if disj then (get s).dual else s
  if i<Tree.size d then ⟨false,follow e.left,i⟩
  else if i<2*Tree.size d then ⟨true,follow e.right,i-Tree.size d⟩
  else if i<3*Tree.size d then ⟨false,follow e.again,i-2*Tree.size d⟩
  else ⟨true,follow e.last,i-3*Tree.size d⟩

theorem descend (disj : Bool) (a b : Gate α d) (m : Mode) (i : Nat) :
    (Gate.branch disj a b).atCommand m i =
      let t := turn d disj m i
      (if t.high then b else a).atCommand t.mode t.offset := by
  by_cases a₁ : i<Tree.size d <;> by_cases a₂ : i<2*Tree.size d <;>
    by_cases a₃ : i<3*Tree.size d <;> cases disj <;>
    simp only [Gate.branch,Bool.false_eq_true,↓reduceIte,Gate.atCommand,turn,a₁,a₂,a₃]

def midpoint (d : Nat) : (w : Nat) → Mode → Nat → Vertex w × Mode × Nat
  | 0, m, i => (⟨0,by decide⟩,m,i)
  | w+1, m, i =>
    let t := turn (d+w) true m i
    let u := midpoint d w t.mode t.offset
    (if t.high then upper u.1 else lower u.1,u.2)

theorem select (w : Nat) (f : Vertex w → Gate α d) (m : Mode) (i : Nat) :
    (collect w f).atCommand m i =
      let u := midpoint d w m i
      (f u.1).atCommand u.2.1 u.2.2 := by
  induction w generalizing m i with
  | zero => rfl
  | succ w ih =>
    rw [collect,descend,midpoint]
    cases e : (turn (d+w) true m i).high <;>
      simp only [show d.add w=d+w from rfl,e,Bool.false_eq_true,↓reduceIte,ih,Function.comp_apply]

def read (k : Nat) : Nat → Vertex k → Vertex k → Mode → Nat → Pin (Edge k)
  | 0, x, z, m, i => Tree.place m (if x=z then .o else .x (x,z)) i
  | t+1, x, z, m, i =>
    let u := midpoint (depth k t+1) k m i
    let b := turn (depth k t) false u.2.1 u.2.2
    if b.high then read k t u.1 z b.mode b.offset
    else read k t x u.1 b.mode b.offset

theorem correct (t : Nat) (x z : Vertex k) (m : Mode) (i : Nat) :
    (network k t x z).atCommand m i = read k t x z m i := by
  induction t generalizing x z m i with
  | zero => simp only [network,Gate.atCommand,Tree.direct,Bool.false_eq_true,↓reduceIte,read]
  | succ t ih =>
    rw [network,select,read]
    simp only [descend]
    split <;> apply ih

def raw (t : Nat) (x z : Vertex k) (j : Nat) :=
  grid (Tree.size (depth k t)) (read k t x z root) j

theorem direct (g : Edge k → Bool) (x z : Vertex k) :
    Balanced.predict (time k k) (fun j => load g (raw k x z j.val))=true ↔ Path g x z := by
  have e : (network k k x z).atCommand root=read k k x z root := funext (correct k x z root)
  simpa only [Gate.wire,e,raw] using allPaths g x z

end Rule30.Complexity.Uniform.Reach

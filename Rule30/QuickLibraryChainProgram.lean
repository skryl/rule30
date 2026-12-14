import Rule30.QuickLibraryChainWord

/-!
Program any finite list of actual operands, together with the raw
starting bit and an arbitrary tail of the register after all those
writes. The bounded calculation finds a visit. It supplies no later
commands or patches to the automaton.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

def Visit.operands (v : Visit) (x : Row) : Nat → List Bool
  | 0 => []
  | k+1 => v.stage.datum x v.number :: (v.advance x).operands x k

def Visit.word (v : Visit) (x : Row) := v.stage.memory x v.number

def requirement (a : Bool) (tail : List Bool) (i : Nat) := (a::tail)[i]?.getD false

namespace Stage

def update (c : Stage) (x : Row) (a datum : Bool) :=
  datum ^^ (c.rule x).issue a

def request (c : Stage) (x : Row) (a : Bool) (tail : List Bool) (k : Nat) : List Bool → Nat
  | [] =>
    c.number x (requirement a tail) (tail.length+1) + k*2^(tail.length+1)
  | d::u =>
    2*(c.child x a).request x (c.update x a d) tail k u + (c.phase x a).toNat

variable {x : Row} (c : Stage) (h : Levels x)

theorem bound (x : Row) (a : Bool) (tail : List Bool) (k : Nat) (u : List Bool) :
    k≤c.request x a tail k u := by
  induction u generalizing c a with
  | nil =>
    rw [request]
    have v := Nat.le_mul_of_pos_right k (Nat.two_pow_pos (tail.length+1))
    omega
  | cons d u ih =>
    rw [request]
    have v := ih (c.child x a) (c.update x a d)
    omega

include h

private theorem terminal (a : Bool) (tail : List Bool) (k : Nat) :
    let m := c.request x a tail k []
    ∀ i<tail.length+1, c.memory x m i=requirement a tail i := by
  intro m i hi
  let q := c.number x (requirement a tail) (tail.length+1)
  have same : c.Same x m q (tail.length+1) := by
    rw [c.same h]
    dsimp only [m,request,q]
    rw [Nat.add_mul_mod_self_right]
  exact (same i hi).trans ((c.realizes h _ _).2 i hi)

omit h in
private theorem give (a b d : Bool) (e : (b ^^ d)=(a ^^ d)) : b=a := by
  cases a <;> cases b <;> cases d <;> first | rfl | contradiction

theorem program (a : Bool) (tail : List Bool) (k : Nat) (u : List Bool) :
    let v : Visit := ⟨c,c.request x a tail k u⟩
    v.address x=a ∧ v.operands x u.length=u ∧
      ∀ i<tail.length, (v.path x u.length).word x (i+1)=tail[i]?.getD false := by
  induction u generalizing c a with
  | nil =>
    have g := c.terminal h a tail k
    exact ⟨g 0 (by omega),rfl,fun i hi => g (i+1) (by omega)⟩
  | cons d u ih =>
    let q := (c.child x a).request x (c.update x a d) tail k u
    let w : Visit := ⟨c.child x a,q⟩
    let m := 2*q+(c.phase x a).toNat
    let v : Visit := ⟨c,m⟩
    have here : c.read x m=a := c.pair h q a
    have half : m/2=q := by unfold m;cases c.phase x a <;> simp <;> omega
    have next : v.advance x=w := by
      change (⟨c.child x (c.read x m),m/2⟩ : Visit)=w
      rw [here,half]
    obtain ⟨now,read,old⟩ := ih (c.child x a) (c.update x a d)
    have y : (c.child x a).read x q=c.update x a d := now
    have g := c.result h m
    rw [here,half,y,update] at g
    have input : c.datum x m=d := give _ _ _ g.symm
    refine ⟨here,?_,?_⟩
    · change c.datum x m :: (v.advance x).operands x u.length=d::u
      rw [input,next]
      exact congrArg (List.cons d) read
    have cut (v : Visit) (i : Nat) : v.path x (i+1)=(v.advance x).path x i := by
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg (fun w => Visit.advance w x) ih
    change ∀ i<tail.length, (v.path x (u.length+1)).word x (i+1)=_
    rw [cut,next]
    exact old

end Stage
end Rule30.Quick.Seven.Library.Chain

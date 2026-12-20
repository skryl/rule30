import Rule30.BobbinLogicTailPair

/-!
One active stack, one pending stack, and two prepared control words.
The selected digit drives both control words and the push multiplier.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open Drift (Sends realizes convert)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 12000

theorem postLength (b : Bool) (q : Nat) : (post b q).length = 75+37*q := by
  simp only [post,List.length_append,idle,List.length_replicate,
    show (Ages.body b).length=67 by cases b <;> rfl,show Ages.suffix.length=8 by rfl]
  omega

theorem closeLength (b : Bool) (q : Nat) : (close b q).length = 75+37*q := by
  simp only [close,List.length_append,idle,List.length_replicate,
    show (Ages.toBody b).length=66 by cases b <;> rfl,show Ages.suffix.length=8 by rfl,
    List.length_cons,List.length_nil]
  omega

def program (q : Nat) (n z : Bool → Nat) (f : Bool → Program) : Program :=
  ⟨Ages.left ++ Memory.pair fun b =>
    convert (post b q) (window q (n b)) ((f b).middle ++ Reel.ticks 2 (z b)),
    (Memory.pair fun b => convert (window q (n b)) (close b q) (f b).last) ++ Ages.right⟩

theorem works {q : Nat} {n : Bool → Nat} (h : ∀b,n b ≤ q+2) (z : Bool → Nat)
    (f : Bool → Program) : Works q n z (program q n z f) f := by
  intro b
  have m := (Ages.enter b).join (Memory.choose b fun a =>
    convert (post a q) (window q (n a)) ((f a).middle ++ Reel.ticks 2 (z a)))
  have t := (Memory.choose b fun a =>
    convert (window q (n a)) (close a q) (f a).last).join (Ages.leave b)
  rw [List.append_nil] at t
  exact ⟨m.thenRun (realizes _ _ _ ((postLength b q).trans (fits (h b)).symm)),
    t.thenRun (realizes _ _ _ ((fits (h b)).trans (closeLength b q).symm))⟩

def value : Word → Nat
  | [] => 0
  | b::w => 5*value w+Ages.digit b

theorem append (x y : Word) : value (x++y) = value x + 5^x.length * value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih =>
    rw [List.cons_append,value,ih,Nat.left_distrib,value,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (5^x.length) 5,Nat.mul_assoc]
    omega

def store (c : Program) (front pending : Word) :=
  loaded c (value front) (value pending.reverse)

def cost (w : Bool → Word) := max (w false).length (w true).length - 2
def count (w : Bool → Word) := fun b => (w b).length
def payload (w : Bool → Word) := fun b => value (w b).reverse
def encode (w : Bool → Word) := program (cost w) (count w) (payload w)

theorem ready (w : Bool → Word) (f : Bool → Program) :
    Works (cost w) (count w) (payload w) (encode w f) f := by
  apply works
  intro b
  cases b <;> unfold count cost <;> omega

theorem writes {q : Nat} {w : Bool → Word} {c : Program} {f : Bool → Program}
    (h : Works q (count w) (payload w) c f) (b : Bool) (x y : Word) :
    turns (store c (b::x) y) (81+37*q) = store (f b) x (y++w b) := by
  rw [store,store,value,List.reverse_append,append,List.length_reverse]
  exact run h b (value x) (value y.reverse)

theorem tick (w : Bool → Word) (f : Bool → Program) (b : Bool) (x y : Word) :
    turns (store (encode w f) (b::x) y) (81+37*cost w) = store (f b) x (y++w b) :=
  writes (ready w f) b x y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail

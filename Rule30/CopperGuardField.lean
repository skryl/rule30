import Rule30.CopperGuardScreenRail

/-!
Two independent lists of arbitrary length drive Bobbin. In the
early field every high writes five twos. In the later field
every high writes five threes. Complementary later inputs even
out the first field's contribution to the next sweep length.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

def expand (n : Nat) (w : Word) := w.flatMap (List.replicate n)
def benign (b : Bool) : Word := false::five b++zeros 4
def pads (w : Word) := w.flatMap benign
def mass (m n : Nat) := (n+1)*m
def extra (n : Nat) := 5*(n+1)
def noise (m n : Nat) := mass m n+n+extra n
def low (x y : Word) := expand (y.length+1) x
def high (x y : Word) := (low x y).map Bool.not++y++List.replicate (extra y.length) true
def A (x y : Word) := (low x y).count true
def B (x y : Word) := (high x y).count true
def C (x y : Word) := mass x.length y.length+y.count true+extra y.length
def inner (r : Nat) (x y : Word) :=
  blocks (low x y)++blocks (zeros (r+1))++pads (high x y)
def records (a b r : Nat) (x y : Word) :=
  blocks (zeros a)++inner r x y++blocks (zeros b)++zeros 3
def input (a b r : Nat) (x y : Word) := load (records a b r x y)
def width (r m n : Nat) := 5*mass m n+5*(r+1)+10*noise m n
def span (a b r m n : Nat) := 5*a+width r m n+5*b+3

theorem expandSize (n : Nat) (w : Word) :
    (expand n w).length=n*w.length ∧ (expand n w).count true=n*w.count true := by
  induction w with
  | nil => simp [expand]
  | cons b w ih =>
    rw [expand,List.flatMap_cons,←expand,List.length_append,List.length_replicate,
      List.count_append,List.count_replicate,ih.1,ih.2,List.length_cons,Nat.mul_succ]
    cases b <;> simp [List.count_cons,Nat.mul_succ] <;> omega

theorem padsSize (w : Word) :
    (pads w).length=10*w.length ∧ (pads w).count true=5*w.count true := by
  induction w with
  | nil => simp [pads]
  | cons b w ih =>
    rw [pads,List.flatMap_cons,←pads,List.length_append,List.count_append,ih.1,ih.2]
    cases b <;> simp [benign,five,zeros,List.count_cons] <;> omega

theorem direct (x y : Word) :
    (low x y).length=mass x.length y.length ∧ A x y=(y.length+1)*x.count true :=
  expandSize _ _

theorem dual (w : Word) : w.count true+(w.map Bool.not).count true=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem complement (x y : Word) :
    (high x y).length=noise x.length y.length ∧ A x y+B x y=C x y := by
  have d := dual (low x y)
  rw [(direct x y).1] at d
  simp only [A,B,C,high,List.count_append,List.length_append,List.length_map,
    List.length_replicate,List.count_replicate,if_pos (by decide : true==true),
    noise,(direct x y).1]
  exact ⟨trivial,by omega⟩

theorem limits (x y : Word) :
    extra y.length≤B x y ∧ C x y≤noise x.length y.length ∧
    noise x.length y.length-C x y≤y.length := by
  have u := List.count_le_length (a:=true) (l:=y)
  simp only [B,C,high,List.count_append,List.count_replicate,if_pos (by decide : true==true),noise]
  omega

theorem empty (x y : Word) : A x y=0 ↔ true∉x := by
  rw [(direct x y).2,Nat.mul_eq_zero]
  simp [List.count_eq_zero]

theorem wide (x y : Word) (h : true∈x) : y.length+1≤A x y := by
  rw [(direct x y).2]
  exact Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr h)

theorem innerSize (r : Nat) (x y : Word) :
    (inner r x y).length=width r x.length y.length ∧
    (inner r x y).count true=5*C x y := by
  simp only [inner,List.length_append,List.count_append,GuardBobbin.size,
    GuardBobbin.many,(padsSize _).1,(padsSize _).2,(direct x y).1,(complement x y).1,
    List.count_eq_zero.mpr (GuardBobbin.noHigh _),zeros,List.length_replicate,List.count_replicate,beq_iff_eq,if_neg (by decide : false≠true)]
  have f := (complement x y).2
  unfold A B at f
  unfold width
  omega

theorem extent (a b r : Nat) (x y : Word) :
    (records a b r x y).length=span a b r x.length y.length ∧
    (records a b r x y).count true=5*C x y := by
  simp [records,span,GuardBobbin.size,GuardBobbin.many,(innerSize r x y).1,
    (innerSize r x y).2,zeros,List.count_replicate,Nat.add_assoc]

end Rule30.Copper.GuardField

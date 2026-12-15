import Rule30.CompassBellApertureSevenSoundTune

/-! In four-m data slots one contiguous run of m slots
may be missing. The second half uses complementary slots.
Each data symbol writes exactly one U. A missing run transfers
m writes across D, turning the 3-to-1 comparison into a tie. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open SparseTag
open SparseTag.Strike (U D)

def negate (x : Bits) := x.map (!·)
def ones : Bits → Nat
  | [] => 0
  | b::w => b.toNat+ones w
def unit (b : Bool) := if b then SparseTag.frame U else List.replicate 14 false
def slots (x : Bits) := x.flatMap unit
def runOf (n : Nat) (b : Bool) := slots (List.replicate n b)
def input (x : Bits) :=
  slots x++SparseTag.frame D++slots (negate x)++SparseTag.frame none

theorem width (x : Bits) : (slots x).length=14*x.length := by
  induction x with
  | nil => rfl
  | cons b w ih =>
    change (unit b++slots w).length=_
    rw [List.length_append,show (unit b).length=14 by cases b <;> rfl,ih,List.length_cons]
    omega

theorem join (x y : Bits) : slots (x++y)=slots x++slots y := List.flatMap_append

theorem sum (x y : Bits) : ones (x++y)=ones x+ones y := by
  induction x with
  | nil => simp [ones]
  | cons b x ih => rw [List.cons_append,ones,ih,ones,Nat.add_assoc]

theorem both (x : Bits) : ones x+ones (negate x)=x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [negate,ones] at * <;> omega

theorem copies (m : Nat) (b : Bool) : ones (List.replicate m b)=m*b.toNat := by
  induction m with
  | zero => simp [ones]
  | succ m ih => rw [List.replicate_succ,ones,ih,Nat.succ_mul,Nat.add_comm]

theorem written (x : Bits) : Sweep 0 (slots x) 0 (stream (Depth.group (ones x))) False := by
  induction x with
  | nil => exact idle _
  | cons b x ih =>
    have g : Sweep 0 (unit b) 0 (stream (Depth.group b.toNat)) False := by
      cases b
      · exact (SparseTag.pass 0 (unit false)).iff (by decide +kernel)
      exact SparseTag.written U
    rw [ones,Depth.add,stream_append]
    exact (g.join ih).iff (by simp)

theorem sweep (x : Bits) :
    Sweep 0 (input x) 0 (stream (Depth.line (ones x) (ones (negate x)) false)) False := by
  have g := (((written x).join (SparseTag.written D)).join (written (negate x))).join
    (SparseTag.written none)
  simp only [input,Depth.line,Depth.arm,stream_append,List.append_assoc,Duel.tag,
    Bool.false_eq_true,if_false,if_true] at *
  exact g.iff (by simp)

structure Data where
  n : Nat
  left : Bits
  right : Bits
  lw : left.length=n+1
  rw : right.length=n+1
  active : ones left+ones right=n+1

namespace Data
variable (a : Data) (p : Nat) (b : Bool)

def m := a.n+1
def size := 14*(8*a.m+2)
def block := List.replicate p true++List.replicate a.m b++List.replicate (a.m-p) true
def bits := a.left++a.block p b++a.right
def raw := input (a.bits p b)

theorem length (l : p≤a.m) : (a.bits p b).length=4*a.m := by
  simp only [bits,block,List.length_append,List.length_replicate,a.lw,a.rw]
  unfold m at *;omega

theorem full (l : p≤a.m) : (a.raw p b).length=a.size := by
  simp only [raw,input,List.length_append,width,negate,List.length_map,a.length p b l,
    show (SparseTag.frame D).length=14 from rfl,show (SparseTag.frame none).length=14 from rfl]
  unfold size;omega

theorem total (l : p≤a.m) :
    ones (a.bits p b)=if b then 3*a.m else 2*a.m := by
  have g : ones a.left+ones a.right=a.m := a.active
  cases b <;> simp [bits,block,sum,copies] <;> omega

theorem complement (l : p≤a.m) :
    ones (negate (a.bits p b))=if b then a.m else 2*a.m := by
  have g := both (a.bits p b)
  rw [a.length p b l,a.total p b l] at g
  cases b <;> simp at g ⊢ <;> omega

theorem load (l : p≤a.m) :
    let k := if b then 3*a.m else 2*a.m
    Sweep 0 (a.raw p b) 0 (stream (Depth.line k (4*a.m-k) false)) False := by
  have g := sweep (a.bits p b)
  rw [a.total p b l,a.complement p b l] at g
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at g ⊢
  · rw [show 4*a.m-2*a.m=2*a.m by omega];exact g
  rw [show 4*a.m-3*a.m=a.m by omega];exact g

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer

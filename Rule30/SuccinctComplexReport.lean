import Rule30.SuccinctComplexCloser

/-!
The enable sheet's width specifies the number of command pins.
It is padded on the west with zeros to match the data sheet, which
includes the receiver. Both words are printed east to west.
-/
namespace Rule30.Succinct.Complex.Report
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor
open Charge.Check.Compact (substitute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def mirror := substitute (fun b => [b])

theorem flip (w : Word) : (mirror w).expand=w.expand.reverse := by
  rw [mirror,Charge.Check.Compact.reverse]
  simp

theorem flipCost (w : Word) : (mirror w).code.length=w.code.length := by
  unfold mirror
  induction w with
  | lit v =>
    simp [substitute,Word.code,number_length]
  | join u v a b =>
    rw [substitute,Nor.joinCost,Nor.joinCost,a,b,Nat.add_comm v.code.length]
  | copies n v h =>
    rw [substitute,Nor.copiesCost,Nor.copiesCost,h]

def control (d : Bool) (w : Word) : Word :=
  .join (.lit (Sheet.base d)) (mirror (substitute (Sheet.tile d) w))
def data (u : Word) := Word.join (control true u) (ending (10*u.width))
def mask (v : Word) := control false v

theorem front (d : Bool) (w : Word) :
    (control d w).expand=Sheet.base d ++ w.expand.flatMap (Sheet.tile d) := by
  rw [control,Word.expand,Word.expand,flip,Charge.Check.Compact.reverse,List.reverse_reverse]

theorem count (d : Bool) (w : Word) :
    (control d w).width=Bell.start (10*w.width) := by
  rw [←Word.length,front,List.length_append,Sheet.base_size,
    Charge.Check.Compact.flatSize _ _ (Sheet.tile_size d),Word.length,Bell.start]
  omega

theorem bounds (w : Word) :
    (data w).width=Program.size (10*w.width)+1 ∧
      (mask w).width=Bell.start (10*w.width) := by
  exact ⟨by rw [data,Word.width,count,span],count false w⟩

theorem controlCost (d : Bool) (w : Word) :
    (control d w).code.length≤287580*w.code.length+115 := by
  have a := Charge.Check.Compact.names (Sheet.base d)
  rw [Sheet.base_size] at a
  have b := Sheet.subcost d w
  rw [control,Nor.joinCost,flipCost]
  omega

def join (x y : Word) :=
  List.zipWith (· || ·) x.expand (y.expand ++ List.replicate (x.width-y.width) false)

def amount (y : Word) := (y.width-36)/9586

def seed (x y : Word) : Seed :=
  ⟨↑(Program.anchor (amount y))+1-↑x.width,.lit (join x y).reverse⟩

theorem port (v : Word) : amount (mask v)=10*v.width := by
  rw [amount,(bounds v).2,Bell.start]
  omega

theorem tail (v : List Bool) :
    List.zipWith (· || ·) v (List.replicate v.length false)=v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [List.length_cons,List.replicate_succ,List.zipWith_cons_cons,ih,Bool.or_false]

theorem together (u v : Word) (h : u.width=v.width) :
    join (data u) (mask v)=Sheet.tape (commands (u.expand.zip v.expand)) ++
      (ending (10*u.width)).expand := by
  have a : (control true u).expand.length=(mask v).expand.length := by
    rw [Word.length,Word.length,mask,count,count,h]
  have e : (data u).width-(mask v).width=(ending (10*u.width)).expand.length := by
    rw [data,Word.width,mask,count,count,h,Word.length]
    omega
  rw [join,e,data,Word.expand,List.zipWith_append a,tail,mask,front,front,
    List.zipWith_append (by rw [Sheet.base_size,Sheet.base_size]),
    Sheet.mergeBase _ (by decide),Sheet.mergeTiles _ (by decide) (by decide)]
  rfl

theorem budget (u v : Word) {e : Nat} (t : u.width≤2^e) :
    (Sheet.code (data u) (mask v)).length≤287580*(u.code.length+v.code.length)+62400+2*e := by
  have a := controlCost true u
  have b := controlCost false v
  have c := cost (10*u.width)
  have z : copies (10*u.width)≤2^(e+15) := by
    have f := Program.charge (10*u.width)
    have d : Program.pad (10*u.width)<20 := by unfold Program.pad;omega
    have k := Nat.two_pow_pos e
    rw [Nat.pow_add,show 2^15=32768 by decide]
    unfold copies Program.cap
    omega
  have l := Nor.logBound z
  rw [Sheet.code,List.length_append,data,Nor.joinCost,mask]
  omega

end Rule30.Succinct.Complex.Report

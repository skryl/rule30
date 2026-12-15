import Rule30.ForwardLoomScaleCompare

/-! The script shape fixes both the position and the lower inverse.
No pin value or comparison result enters this geometry. -/
namespace Rule30.ForwardLoom.Scale
open Weave Weave.Block

def flips : Script → Nat
  | [] => 0
  | none::w => 1+flips w
  | some _::w => flips w

theorem repetition (a : Bool) (w : Script) (n : Nat) :
    let u := List.replicate n (some a)++w
    base u=2969*n+base w ∧
    width (program u)=3885*n+width (program w) ∧
    offset (program u)=91*n+offset (program w) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,base,show Weave.clock (some a)=2969 from rfl,
      show program (some a::(List.replicate n (some a)++w))=
        triple a++program (List.replicate n (some a)++w) from rfl,
      width_add,offset_add,(triple_size a).1,(triple_size a).2]
    omega

theorem dimensions (w : Script) :
    base (expand w)=80163*trials w+954*flips w ∧
    width (program (expand w))=104895*trials w+1242*flips w ∧
    offset (program (expand w))=2457*trials w+32*flips w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a w ih =>
    cases a with
    | none =>
      rw [expand,base,trials,flips,show Weave.clock none=954 from rfl,
        show program (none::expand w)=Block.turn::program (expand w) by rfl,width,offset,
        show span Block.turn=1242 from rfl,show skew Block.turn=32 from rfl]
      omega
    | some a =>
      rw [expand,trials,flips]
      have h := repetition a (expand w) 27
      dsimp only at h
      omega

theorem layout (w : Script) (k : Nat) :
    pin w=1165+24732*↑(trials w)+288*↑(flips w) ∧
    stop w k=1085+80163*trials w+954*flips w+4203*k ∧
    17+offset (wire w k)=39+2457*trials w+32*flips w+81*k := by
  have := dimensions w
  have f (n : Nat) : offset (track n)=27*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show track (n+1)=weigh::track n from List.replicate_succ,offset,ih,
        show skew weigh=27 from rfl]
      omega
  rw [pin,start,closed,width_add,show width [erase]=1293 from rfl,stop,wire,line,
    offset_add,closed,offset_add,show offset [erase]=22 from rfl,f]
  omega

end Rule30.ForwardLoom.Scale

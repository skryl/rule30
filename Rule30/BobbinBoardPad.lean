import Rule30.ForwardLoomBobbinBits

/-! A literal suffix for the phase-two receiver. Three earlier
single-zero writes shift the append position so the X written by
the test returns at phase three. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 10000

def prelude : Word :=
  [false,true,true,true,false,false,false,false,true,true,true,false,false,false,true,
   false,false,false]
def ending : Word := [false,false,false,false,true,false,true,true,false,false]
def suffix (n : Nat) := prelude++(List.replicate (20*n) true++ending)
def begin2 : Tape := [3,3,3,2,2,2,0]
def end2 : Tape := [2,3,3]
def tail2 (n : Nat) := begin2++(List.replicate (20*n) 3++end2)
def tail3 : Tape := [3,3,3,2,3]
def before := children [3,3,3,2,2,2]

theorem gapCount (m : Nat) :
    count 2 (List.replicate m true)=⟨2,List.replicate m 3⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.replicate_succ,count,ih]
    rfl

theorem gapSend (n : Nat) : send 2 (List.replicate (20*n) 3)=⟨2,[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show List.replicate (20*n+20) (3 : Digit)=
      List.replicate 20 3++List.replicate (20*n) 3 from rfl,send.append,
      show send 2 (List.replicate 20 3)=⟨2,[]⟩ from rfl]
    exact ih

theorem size (n : Nat) :
    (suffix n).length=28+20*n ∧ (suffix n).count true=10+20*n := by
  rw [suffix,List.length_append,List.length_append,List.length_replicate,
    show prelude.length=18 from rfl,show ending.length=10 from rfl,
    List.count_append,List.count_append,show prelude.count true=7 from rfl,
    show ending.count true=3 from rfl,List.count_replicate]
  simp <;> omega

theorem prepare (n : Nat) : count 1 (suffix n)=⟨4,tail2 n⟩ := by
  rw [suffix,count.append,show count 1 prelude=⟨2,begin2⟩ from rfl]
  change pre begin2 (count 2 (List.replicate (20*n) true++ending))=_
  rw [count.append,gapCount]
  rfl

theorem advance (n : Nat) : send 4 (tail2 n)=⟨4,tail3⟩ := by
  rw [tail2,send.append,show send 4 begin2=⟨2,[3,3,3,2]⟩ from rfl]
  change pre [3,3,3,2] (send 2 (List.replicate (20*n) 3++end2))=_
  rw [send.append,gapSend]
  rfl

theorem mark : send 4 tail3=⟨3,[3]⟩ := rfl

theorem joined (a b : Tape) : children (a++b)=children a++children b := by
  rw [children,List.flatMap_append]
  rfl

theorem dark (m : Nat) : children (List.replicate m 3)=List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.replicate_succ,children,List.flatMap_cons,←children,ih]
    rfl

theorem layout (n : Nat) :
    children (tail2 n)=before++(true::(List.replicate (20*n+4) false++children end2)) := by
  rw [tail2,joined,joined,dark,List.replicate_succ,List.replicate_succ,
    List.replicate_succ,List.replicate_succ]
  rfl

theorem payment : before.length=18 ∧
    children (scan 4 before).ones=[false,false,false] := ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Return

import Rule30.ForwardLoomGridSource

/-! Read the two operands from disjoint fields, without comparing
them or running the cyclic tag program. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (U V group)
open Cadence (pad)

def operand (n : Nat) (w : Word) := (8*scale n-Pivot.blocks w).log2/3
def leading : Word → Nat
  | true::false::w => leading w+1
  | _ => 0
def operand2 (n i : Nat) (w : Word) := (leading (w.drop (span n i))).log2/3

variable (n : Nat) {i j : Nat}

theorem parse4 (s : Cadence.Flags) (w : Word) :
    Pivot.blocks (pad s++(true::w))=s.length := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change Pivot.blocks (false::p.1::p.2.1::p.2.2::(pad s++(true::w)))=_
    rw [Pivot.blocks,ih,List.length_cons]

theorem parseU (m : Nat) (w : Word) : leading (group true m++(false::w))=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change leading (true::false::(group true m++(false::w)))=_
    rw [leading,ih]

theorem parsed (h : i≤n) (j : Nat) : operand n (input n i j)=i := by
  have x := le n h;have y := pos n
  have d : ∃w,tail n i j=true::w := by
    rw [tail,lead,show 16*scale n-2*scale i=(16*scale n-2*scale i-1)+1 by omega,group.eq_2]
    exact ⟨_,rfl⟩
  obtain ⟨w,e⟩ := d
  rw [operand,input,batch,edge,List.append_assoc]
  change (8*scale n-Pivot.blocks (pad (flags n i)++tail n i j)).log2/3=i
  rw [e,parse4,blocks n h,show 8*scale n-count n i=2^(3*i) by unfold count;change _=scale i;omega,
    Nat.log2_two_pow];omega

theorem parsed2 (h : i≤n) (l : j≤n) : operand2 n i (input n i j)=j := by
  have x := le n l;have y := pos n
  have d : ∃w,center n (scale j)++endRun n i=group true (2*scale j)++(false::w) := by
    rw [center,show 16*scale n-4*scale j=(16*scale n-4*scale j-1)+1 by omega,
      group.eq_2,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨w,e⟩ := d
  rw [operand2,input,batch,←edgeSize n h,List.drop_left,e,parseU,
    scale,←Nat.pow_succ',Nat.log2_two_pow]
  omega

end Rule30.ForwardLoom.Grid

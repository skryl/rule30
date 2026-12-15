import Rule30.ForwardLoomSelectDiagnostic

/-! Two arbitrary runs of identical four-token blocks. The pair
of Ds preserves a signed value. The physical length determines
both spacing and the number of blocks across the two runs. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank put)

def block : Bits := [true,true,false,false]
def arm : Nat → Bits
  | 0 => []
  | n+1 => block++arm n

def pair (m n : Nat) := arm m++(false::(arm n++[true]))
def fields (m n : Nat) := letters (pair m n)
def raw (d m n : Nat) (b : Bool) := Select.raw d (fields m n) b
def width (l : Nat) := 4*l+2
def size (d l : Nat) := 28*(2^d*(2*l+3))

variable (d m n : Nat) (b : Bool)

theorem runLength : (arm m).length=4*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [arm,List.length_append,ih,show block.length=4 from rfl];omega

theorem count : (pair m n).length=width (m+n) := by
  simp only [pair,List.length_append,List.length_cons,List.length_nil,runLength,width];omega

theorem frameCount : (fields m n).length=width (m+n) := by
  rw [fields,letters,List.length_map,count]

theorem dimensions : Select.size d (fields m n)=size d (m+n) := by
  rw [Select.size,Lift.size,Select.inner,List.length_cons,List.length_cons,frameCount,width,
    show 4*(m+n)+2+1+1+2=2*(2*(m+n)+3) by omega,size,Nat.mul_left_comm (2^d)]
  omega

theorem length : (raw d m n b).length=size d (m+n) := by rw [raw,Select.length,dimensions]

theorem active (z : Int) : (arm m).foldl put z=z-2*m := by
  induction m generalizing z with
  | zero => simp [arm]
  | succ m ih =>
    rw [arm,List.foldl_append,ih]
    simp [block,put];omega

theorem value : rank (Select.row (pair m n) b)=2*((m:Int)+b.toNat-n-1) := by
  rw [rank,Select.row,List.foldl_cons,List.foldl_cons,List.foldl_cons,pair,
    List.foldl_append,active,List.foldl_cons,List.foldl_append,active,List.foldl_cons]
  cases b <;> simp [put] <;> omega

theorem charge :
    Select.charge (fields m n) b=0 ↔ m+b.toNat=n+1 := by
  rw [show fields m n=Books.body (pair m n) [] by simp [fields,Books.body,Books.suffix],
    Select.exact]
  simp [zero,value];omega

theorem source :
    Reaches (CTS.initial program (raw d m n b)) ↔ m+b.toNat≠n+1 := by
  rw [raw,Select.source,ne_eq,charge]

end Rule30.SparseTag.Offset

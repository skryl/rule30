import Rule30.WatchHeadCanalPivotResult

/-! Every candidate has a long run of writers. A deletion can
leave an arbitrarily long run both there and in the reserve.
Two different neutral runs implement the two rank gaps. -/
namespace Rule30.SparseTag.Square
open Tide.Duplex.Challenge (batch long)
open Octet (hole)

def copies (w : Bits) : Nat → Bits
  | 0 => []
  | k+1 => w++copies w k

def side (n : Nat) := n+1
def area (n : Nat) := side n*side n
def volume (n : Nat) := area n*side n
def armSize (n : Nat) := 2*volume n
def size (n : Nat) := 14*(23*volume n+2)
def right (n : Nat) := 21*volume n+1

def pack (n : Nat) (w : Bits) :=
  copies (hole true) (side n)++(copies w (side n)++copies (hole false) (side n))
def writer (n : Nat) := pack n (frame (some true))
def silent (n : Nat) (z : Bool) := pack n (hole z)
def wall (n : Nat) := copies (silent n false) (side n)
def full (n : Nat) := copies (writer n) (2*side n)++wall n
def short (n : Nat) (z : Bool) :=
  copies (writer n) (side n)++(copies (silent n z) (side n)++wall n)
def grid (n k : Nat) := copies (full n) k
def reserve (n : Nat) := copies (writer n) (4*area n)
def cut (n : Nat) (z : Bool) :=
  copies (silent n z) (4*area n-side n)++copies (writer n) (side n)
def raised (n : Nat) := grid n (side n)++reserve n
def lowered (n i : Nat) (z : Bool) :=
  grid n i++(short n z++(grid n (n-i)++cut n z))
def tail (n : Nat) := frame (some false)++(batch (armSize n)++frame none)
def intact (n : Nat) := raised n++tail n
def defect (n i : Nat) (z : Bool) := lowered n i z++tail n
def promised (n : Nat) (w : Bits) := w=intact n ∨ ∃i<n,∃z,w=defect n i z

theorem along (w : Bits) (k : Nat) : (copies w k).length=k*w.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem join (w : Bits) (i j : Nat) : copies w (i+j)=copies w i++copies w j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

variable (n i : Nat) (z : Bool)

theorem sidePos : 0<side n := Nat.zero_lt_succ _
theorem sideArea : side n≤area n := Nat.le_mul_of_pos_left _ (sidePos n)
theorem areaVolume : area n≤volume n := Nat.le_mul_of_pos_right _ (sidePos n)
theorem sideVolume : side n≤volume n := Nat.le_trans (sideArea n) (areaVolume n)
theorem sideFit : n<armSize n := by have := sideVolume n;unfold armSize;exact Nat.lt_of_lt_of_le this (by omega)

theorem writerLength : (writer n).length=42*side n := by
  rw [writer,pack,List.length_append,List.length_append,along,along,along,
    show (hole true).length=14 from rfl,show (hole false).length=14 from rfl,
    show (frame (some true)).length=14 from rfl]
  omega

theorem silentLength : (silent n z).length=42*side n := by
  rw [silent,pack,List.length_append,List.length_append,along,along,along,
    show (hole true).length=14 from rfl,show (hole false).length=14 from rfl,
    show (hole z).length=14 from rfl]
  omega

theorem fullLength : (full n).length=126*area n := by
  rw [full,wall,List.length_append,along,along,writerLength,silentLength,area]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  omega

theorem shortLength : (short n z).length=126*area n := by
  rw [short,wall,List.length_append,List.length_append,along,along,along,writerLength,
    silentLength,silentLength,area]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  omega

theorem gridLength : (grid n i).length=126*(i*area n) := by
  rw [grid,along,fullLength,Nat.mul_left_comm]

theorem reserveLength : (reserve n).length=168*volume n := by
  rw [reserve,along,writerLength,volume]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  omega

theorem cutLength : (cut n z).length=168*volume n := by
  have := sideArea n
  rw [cut,List.length_append,along,along,silentLength,writerLength,←Nat.add_mul,
    Nat.sub_add_cancel (by omega)]
  have a := reserveLength n
  rwa [reserve,along,writerLength] at a

theorem raisedLength : (raised n).length=294*volume n := by
  rw [raised,List.length_append,gridLength,reserveLength,Nat.mul_comm (side n) (area n),←volume]
  omega

theorem loweredLength (l : i≤n) : (lowered n i z).length=294*volume n := by
  have a : i*area n+area n+(n-i)*area n=volume n := by
    rw [←Nat.succ_mul,←Nat.add_mul,show i+1+(n-i)=side n by unfold side;omega,
      Nat.mul_comm];rfl
  rw [lowered,List.length_append,List.length_append,List.length_append,gridLength,
    shortLength,gridLength,cutLength]
  omega

theorem tailLength : (tail n).length=14*(armSize n+2) := by
  rw [tail,List.length_append,List.length_append,long,show (frame none).length=14 from rfl,
    show (frame (some false)).length=14 from rfl]
  omega

theorem length : (intact n).length=size n := by
  rw [intact,List.length_append,raisedLength,tailLength,armSize,size]
  omega

theorem width (h : i≤n) : (defect n i z).length=size n := by
  rw [defect,List.length_append,loweredLength n i z h,tailLength,armSize,size]
  omega

theorem formed {w : Bits} (p : promised n w) : w.length=size n := by
  rcases p with rfl|⟨i,h,z,rfl⟩
  · exact length n
  exact width n i z (Nat.le_of_lt h)

end Rule30.SparseTag.Square

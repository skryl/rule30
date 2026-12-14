import Rule30.DualStock
import Rule30.Simulation

/-!
The initial rows are literal instances of the project's finite-input
encoding. Pad the finite word to a whole number of background periods
so that every input uses the same left phase.
-/
namespace Rule30.Twin.Dual
open RingScan

structure Job where
  ops : List Update
  init : Pair

structure Stock where
  onset : Nat
  length : Nat
  pos : 0<length
  period : Repeats background onset length

theorem stock_exists : Nonempty Stock := by
  obtain ⟨b,r,h,_,w⟩ := left_period
  exact ⟨⟨b,r,h,w⟩⟩

namespace Stock
variable (s : Stock)

def periodWord : Period where
  bits := List.ofFn (fun j : Fin s.length => background (s.onset+j.val))
  positive := by simpa using s.pos

def size (j : Job) := s.onset+s.length*(40+82*j.ops.length)

theorem large (j : Job) : 40+82*j.ops.length≤s.size j := by
  have a := Nat.le_mul_of_pos_left (40+82*j.ops.length) s.pos
  unfold size
  omega

def payload (j : Job) := List.ofFn (fun i : Fin (s.size j) =>
  input (jobs j.ops) j.init (s.size j-1-i.val))

def encoding (f : List Bool → Job) : Encoding where
  left := s.periodWord
  right := ⟨[false],by decide⟩
  start := fun w => 1-(s.size (f w):Int)
  data := fun w => s.payload (f w)

theorem period_read (j : Job) (m : Nat) :
    s.periodWord.read m=background (s.size j+m) := by
  have a : s.periodWord.read m=background (s.onset+m%s.length) := by
    simp [Period.read,periodWord]
  rw [a]
  let k := 40+82*j.ops.length+m/s.length
  have q : s.size j+m=s.onset+m%s.length+s.length*k := by
    have h := Nat.div_add_mod m s.length
    unfold k size
    rw [Nat.mul_add s.length (40+82*j.ops.length)]
    omega
  rw [q,s.period.multiple k _ (by omega)]

theorem row_eq (f : List Bool → Job) (w : List Bool) :
    (s.encoding f).row w=build (f w).ops (f w).init := by
  let j := f w
  have h := s.large j
  have len : (s.payload j).length=s.size j := by simp [payload]
  funext i
  rw [Encoding.row,build,row]
  dsimp only [encoding]
  change (if i<1-(s.size j:Int) then s.periodWord.read (1-(s.size j:Int)-i-1).toNat else if e : (i-(1-(s.size j:Int))).toNat<(s.payload j).length then (s.payload j).get ⟨_,e⟩ else (⟨[false],by decide⟩ : Period).read ((i-(1-(s.size j:Int))).toNat-(s.payload j).length))=_
  by_cases q : i<1-(s.size j:Int)
  · have u : ¬i>0 := by omega
    rw [if_pos q,if_neg u,s.period_read j]
    have z : s.size j+(1-(s.size j:Int)-i-1).toNat=(-i).toNat := by omega
    rw [z]
    exact (stock j.ops j.init _ (by omega)).symm
  rw [if_neg q]
  by_cases p : i>0
  · rw [if_pos p]
    have a : ¬(i-(1-(s.size j:Int))).toNat<(s.payload j).length := by omega
    rw [dif_neg a]
    simp [encoding,Period.read]
  rw [if_neg p]
  have a : (i-(1-(s.size j:Int))).toNat<(s.payload j).length := by omega
  rw [dif_pos a]
  have z : s.size j-1-(i-(1-(s.size j:Int))).toNat=(-i).toNat := by omega
  simp [encoding,payload,j] at *
  rw [z]

end Stock
end Rule30.Twin.Dual

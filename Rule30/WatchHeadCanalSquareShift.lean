import Rule30.WatchHeadCanalSquareGeneration

/-! Replacing a packet of writers by either dormant type changes
the launch rank by eight or seven times the same positive step.
The number of replaced writers is unbounded. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Octet (hole factor)
set_option maxRecDepth 4500

def Shift (x : Bits) (y : Bool → Bits) :=
  ∃d,∀z,x.length=(y z).length ∧ digit x=digit (y z)+factor z*d

theorem Shift.fixed (x : Bits) : Shift x (fun _ => x) := ⟨0,by simp⟩

theorem Shift.cat {x y : Bits} {a b : Bool → Bits} (u : Shift x a) (v : Shift y b) :
    Shift (x++y) (fun z => a z++b z) := by
  obtain ⟨d,h⟩ := u
  obtain ⟨e,l⟩ := v
  refine ⟨d+2^(3*x.length)*e,fun z => ?_⟩
  rw [List.length_append,List.length_append,concatenate,concatenate,←(h z).1,←(l z).1,
    (h z).2,(l z).2,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (factor z)]
  exact ⟨rfl,by omega⟩

theorem Shift.repeat {x : Bits} {a : Bool → Bits} (u : Shift x a) (k : Nat) :
    Shift (copies x k) (fun z => copies (a z) k) := by
  induction k with
  | zero => exact Shift.fixed _
  | succ k ih => exact u.cat ih

theorem change : Shift (frame (some true)) hole := by
  refine ⟨2^19,fun z => ?_⟩
  cases z <;> decide +kernel

variable (n i : Nat) (z : Bool)

theorem packetShift : Shift (writer n) (silent n) :=
  (Shift.fixed _).cat ((change.repeat (side n)).cat (Shift.fixed _))

theorem cutShift : Shift (reserve n) (cut n) := by
  have g := sideArea n
  have r : 4*area n=4*area n-side n+side n := by omega
  rw [reserve,r,join]
  exact ((packetShift n).repeat (4*area n-side n)).cat (Shift.fixed _)

def earlier (n i : Nat) :=
  grid n i++(copies (writer n) (side n)++copies (hole true) (side n))
def remains (n i : Nat) (w v u : Bits) :=
  copies w n++(copies (hole false) (side n)++
    (copies v n++(wall n++(grid n (n-i)++(u++tail n)))))
def afterFull (n i : Nat) := remains n i (frame (some true)) (writer n) (reserve n)
def afterShort (n i : Nat) (z : Bool) := remains n i (hole z) (silent n z) (cut n z)

theorem later : Shift (afterFull n i) (afterShort n i) :=
  (change.repeat n).cat ((Shift.fixed _).cat
    (((packetShift n).repeat n).cat
      ((Shift.fixed _).cat ((Shift.fixed _).cat ((cutShift n).cat (Shift.fixed _))))))

theorem firstFull (l : i≤n) :
    intact n=earlier n i++(frame (some true)++afterFull n i) := by
  have a : grid n (side n)=grid n i++(full n++grid n (n-i)) := by
    unfold grid
    rw [←show copies (full n) (n-i+1)=full n++copies (full n) (n-i) from rfl,←join,
      show i+(n-i+1)=side n by unfold side;omega]
  have b : copies (writer n) (2*side n)=
      copies (writer n) (side n)++(writer n++copies (writer n) n) := by
    rw [show 2*side n=side n+side n by omega,join]
    rfl
  rw [intact,raised,a,earlier,afterFull,remains,full,b]
  simp only [writer,silent,pack,side,copies,List.append_assoc]

theorem firstShort :
    defect n i z=earlier n i++(hole z++afterShort n i z) := by
  rw [defect,lowered,short,earlier,afterShort,remains]
  simp only [writer,silent,pack,side,copies,List.append_assoc]

end Rule30.SparseTag.Square

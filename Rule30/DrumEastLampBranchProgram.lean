import Rule30.DrumEastLampBranch
import Rule30.DrumEastLampReaderLogic

/-! Infinite unedited slot sequences. Each conditional instruction
retains a literal raw bit on the initial row. Its suffix depends on
earlier instructions and on the opcode, independently of that bit. -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (Held shift shifted code)
open DrumMirror.Rail.Infinite (fixed)
open Roll (atSame plain safePlain)
open Stream (sign source sourceBit left)
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

abbrev Program := Nat → Nat × Bool
def prior (p : Program) : Nat → List Nat
  | 0 => plain 225
  | j+1 =>
    let qs := prior p j
    qs++script (p j).1 (p j).2 (sign qs)

def issued (p : Program) (j : Nat) := script (p j).1 (p j).2 (sign (prior p j))
def tape (p : Program) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => issued p j++tape p (j+1) n

def base (p : Program) (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then code (prior p (-i).toNat) i
  else if i<710 then (start a b).testBit i.toNat else tail (i-12)

def row (p : Program) (a b : Bool) (tail : Row) := shift (base p a b tail) (-12)
def state (p : Program) (a b : Bool) : Nat → Pair
  | 0 => (a,b)
  | j+1 => step (p j).1 (p j).2 (state p a b j)

def origin (p : Program) (a b : Bool) (tail : Row) (j : Nat) :=
  frame (base p a b tail) (225+660*j)

variable (p : Program) (a b : Bool) (tail : Row) (j n : Nat)

theorem grow : prior p (j+1)=prior p j++issued p j := by rw [prior];rfl

theorem extend : prior p (j+n)=prior p j++tape p j n := by
  induction n generalizing j with
  | zero => simp [tape]
  | succ n ih => rw [show j+(n+1)=j+1+n by omega,ih,grow,List.append_assoc,tape]

theorem length : (prior p j).length=225+660*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [grow,List.length_append,issued,count,ih];omega

theorem installed : Held (base p a b tail) (prior p j) 710 (start a b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := fixed (prior p j) (tape p j k) i lo hi
    have v := fixed (prior p k) (tape p k j) i (by rw [length];unfold k;omega) hi
    rw [← extend] at u v
    rw [Nat.add_comm k j] at v
    rw [base,if_pos hi]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem inputs : row p a b tail 209=a ∧ row p a b tail 219=b := selected a b

theorem eastern (i : Int) (l : 698≤i) : row p a b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem active :
    Held (origin p a b tail j) (tape p j n) 690 (wide (state p a b j).1 (state p a b j).2) := by
  induction j generalizing n with
  | zero =>
    have h := installed p a b tail (0+n)
    rw [extend,prior] at h
    exact h.pass (safePlain 225) (loaded a b)
  | succ j ih =>
    have t := ih (n+1)
    rw [tape,issued] at t
    rw [state,step,origin,show 225+660*(j+1)=225+660*j+660 by omega,frame_add]
    exact (execute t).2.2

theorem ready :
    Held (origin p a b tail j) (issued p j++tape p (j+1) n) 690
      (wide (state p a b j).1 (state p a b j).2) := active p a b tail j (n+1)

/-- The incoming data site depends only on the slot number. -/
theorem literal (h : 16≤(p j).1) :
    row p a b tail (-10546-12540*(j:Int))=(p j).2 := by
  let u := prior p j
  let c := xor (p j).2 (sign u)
  let v := suffix (p j).1 (sign u)
  have t := (installed p a b tail (j+1)).tape
  rw [grow,issued,script,if_neg (by omega),← List.append_assoc] at t
  have l : -(19*(u++left c).length:Int)≤source u := by
    rw [List.length_append,show (left c).length=330 by rfl,source];omega
  have hi : source u<0 := by unfold source;omega
  have r := (t (source u) (by rw [List.length_append];unfold c u at *;omega) hi).trans
    (fixed (u++left c) v _ l hi)
  rw [row,shift,show -10546-12540*(j:Int)- -12=source u by
    unfold u;rw [source,length];omega,r,sourceBit]
  exact (show ∀x y : Bool,xor (xor x y) y=x by decide) _ _

theorem port :
    view (row p a b tail) (10452+8580*j) 517=(state p a b (j+1)).2 := by
  have h := ready p a b tail j 0
  rw [issued] at h
  have e := (execute h).2.1
  rw [origin,← frame_add,frame] at e
  rw [view,Stream.Reader.path,row,shifted,state,step]
  exact (atSame (by omega) (by omega)).trans e

theorem lamp :
    view (row p a b tail) (3596+8580*j) 14=(state p a b j).1 := by
  have h := ready p a b tail j 0
  rw [issued] at h
  have e := (execute h).1
  rw [origin,← frame_add] at e
  unfold frame at e
  rw [translate,← run_add] at e
  rw [view,Stream.Reader.path,row,shifted]
  exact (atSame (by omega) (by omega)).trans e

/-- The same selected pin works against both old live records. -/
theorem pin (h : 16≤(p j).1) :
    view (row p a b tail) (7215+8580*j) 11=xor (p j).2 (sign (prior p j)) := by
  have t := ready p a b tail j 0
  rw [issued,script,if_neg (by omega),List.append_assoc] at t
  have e := (Stream.arrived t).2.1
  rw [origin,← frame_add,frame] at e
  rw [view,Stream.Reader.path,row,shifted]
  exact (atSame (by omega) (by omega)).trans e

end Rule30.DrumEast.Lamp.Branch

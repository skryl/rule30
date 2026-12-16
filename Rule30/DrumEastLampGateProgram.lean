import Rule30.DrumEastLampGateCheck

/-! Slot j consumes its own instruction and replaces (a,b) by
(b, g_j(a,b)). The next instruction depends only on the initial
western control. No future operand appears on that tape. -/
namespace Rule30.DrumEast.Lamp.Gate
open DrumMirror.Rail (Held code shift shifted)
open Recurrent (frame frame_add)
open Roll (plain safePlain atSame)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 40000000

abbrev Program := Nat → Op

def tape (p : Program) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => script (p j)++tape p (j+1) n

def west (p : Program) : Row := fun i => code (plain 225++tape p 0 (-i).toNat) i
def base (p : Program) (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west p i else if i<710 then (start a b).testBit i.toNat else tail (i-12)
def row (p : Program) (a b : Bool) (tail : Row) := shift (base p a b tail) (-12)

def state (p : Program) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | j+1 =>
    let s := state p a b j
    (s.2,result (p j) s.1 s.2)

def Live (p : Program) (j : Nat) (x : Row) (a b : Bool) :=
  ∀k,Held x (tape p j k) 690 (wide a b)

theorem tapeLength (p : Program) (j n : Nat) : (tape p j n).length=660*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [tape,List.length_append,length,ih,Nat.mul_succ,Nat.add_comm]

section
variable {x : Row} {a b : Bool} {p : Program} {j : Nat}

theorem Live.left (h : Live p j x a b) (i : Int) (hi : i<0) :
    x i=code (tape p j (-i).toNat) i := by
  exact (h (-i).toNat).tape i (by rw [tapeLength];omega) hi

theorem Live.first (h : Live p j x a b) :
    Packet.Has (frame x 45) 0 20 (975945+2048*a.toNat) := by
  have t : Held x (script (p j)++[]) 690 (wide a b) := h 1
  rw [script,List.append_assoc] at t
  exact Lamp.first t

theorem Live.pin (h : Live p j x a b) : frame x 45 11=a :=
  (h.first 11 (by decide)).symm.trans (by cases a <;> rfl)

theorem Live.emit (h : Live p j x a b) : run (frame x 51) 8 11=a :=
  (activity (g:=p j) (ys:=[]) (h 1) false).1

theorem Live.port (h : Live p j x a b) (f : Bool) :
    contact x f 517=result (p j) (xor a f) b :=
  (cycle (g:=p j) (ys:=[]) (h 1) f).1

theorem Live.transfer (h : Live p j x a b) (f : Bool) :
    Live p (j+1) (next x f) b (result (p j) (xor a f) b) :=
  fun k => (cycle (g:=p j) (ys:=tape p (j+1) k) (h (k+1)) f).2

theorem Live.advance (h : Live p j x a b) :
    Live p (j+1) (frame x 660) b (result (p j) a b) := by
  have t := h.transfer false
  rw [automatic,Bool.xor_false] at t
  exact t

theorem Live.write (h : Live p j x a b) (f v : Bool) :
    Live p (j+1) (replace x f v) b v :=
  fun k => overwrite (g:=p j) (ys:=tape p (j+1) k) (h (k+1)) f v

end

variable (p : Program) (a b : Bool) (tail : Row)

theorem splitTape (j n k : Nat) :
    tape p j (n+k)=tape p j n++tape p (j+n) k := by
  induction n generalizing j with
  | zero => simp [tape]
  | succ n ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+n=j+(n+1) by omega]

theorem installed (r : Nat) :
    Held (base p a b tail) (plain 225++tape p 0 r) 710 (start a b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (plain 225++tape p 0 r)
      (tape p (0+r) k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (plain 225++tape p 0 k)
      (tape p (0+k) r) i
      (by rw [List.length_append,tapeLength];unfold k;omega) hi
    rw [List.append_assoc,← splitTape] at u v
    rw [Nat.add_comm k r] at v
    rw [base,if_pos hi,west]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem inputs : row p a b tail 209=a ∧ row p a b tail 219=b := selected a b

theorem only (u v : Bool) (i : Int) (h : i≠209) (k : i≠219) :
    row p a b tail i=row p u v tail i := by
  simp only [row,shift,base]
  split
  · rfl
  split
  · exact (isolated a b _ (by omega) (by omega)).trans
      (isolated u v _ (by omega) (by omega)).symm
  rfl

theorem exterior (i : Int) (h : 698≤i) : row p a b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem active (j : Nat) : Live p j (epoch (base p a b tail) j)
    (state p a b j).1 (state p a b j).2 := by
  unfold epoch
  induction j with
  | zero => exact fun k => (installed p a b tail k).pass (safePlain 225) (loaded a b)
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,frame_add,state]
    exact ih.advance

theorem periodic (startAt period : Nat) (d : 0<period)
    (repeats : ∀j,startAt≤j → p (j+period)=p j) : eventuallyRepeats (row p a b tail) := by
  have same (j k : Nat) (h : startAt≤j) : tape p (j+period) k=tape p j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [tape,tape,repeats j h,show j+period+1=j+1+period by omega,ih _ (by omega)]
  apply half_period (13*(225+660*(startAt+period))) (13*(225+660*startAt))
    (12540*period) (-12-19*(225+660*((startAt:Int)+period))) (by omega)
  intro i l
  let k := i+12+19*(225+660*((startAt:Int)+period))
  have neg : k<0 := by unfold k;omega
  have u := (active p a b tail (startAt+period)).left k neg
  have v := (active p a b tail startAt).left k neg
  rw [same _ _ (Nat.le_refl _)] at u
  rw [epoch,frame] at u v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

end Rule30.DrumEast.Lamp.Gate

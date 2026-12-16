import Rule30.DrumEastLampThreeStep

/-! A single plain command repeated forever sustains all three bits.
The west tape is independent of the three inputs and of the east tail. -/
namespace Rule30.DrumEast.Lamp.Three
open DrumMirror.Rail (Held code shift shifted)
open Recurrent (frame frame_add frame_zero)
open Roll (plain safePlain atSame)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def west : Row := fun i => code (plain (-i).toNat) i
def base (a b c : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west i else if i<710 then (start a b c).testBit i.toNat else tail (i-12)
def row (a b c : Bool) (tail : Row) := shift (base a b c tail) (-12)

def epoch (x : Row) (j : Nat) := frame x (225+90*j)
def bit (q b : Bool) : Nat → Bool
  | 0 => b
  | j+1 => xor (bit q b j) q

def Live (x : Row) (a b c : Bool) := ∀k,Held x (plain k) 660 (word a b c)

theorem add (m n : Nat) : plain (m+n)=plain m++plain n := by
  induction m with
  | zero => simp [plain]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [plain,List.replicate_succ,List.cons_append] at ih ⊢
    rw [ih]

section
variable {x : Row} {a b c : Bool}

theorem Live.left (h : Live x a b c) (i : Int) (hi : i<0) : x i=west i :=
  (h (-i).toNat).tape i (by rw [plain,List.length_replicate];omega) hi

theorem Live.read (h : Live x a b c) : x 17=a ∧ x 655=b ∧ x 521=c :=
  Three.read (h 0).data

theorem Live.lamp (h : Live x a b c) : run (frame x 3) 8 11=a :=
  Three.lamp (ys:=[]) (h 4)

theorem Live.ports (h : Live x a b c) (w : Bool) :
    run x 1 516=earlyBit a b c ∧ second x w 517=lateBit a b :=
  ⟨(Three.ports (ys:=[]) (h 90) w).1,(Three.ports (ys:=[]) (h 90) w).2.1⟩

theorem Live.write (h : Live x a b c) (v w : Bool) :
    Live (update x v w) a (dataB a b v) (dataC a c w) := by
  intro k
  have t := h (90+k)
  rw [add] at t
  exact Three.write t v w

theorem Live.advance (h : Live x a b c) :
    Live (frame x 90) a (xor b a) (xor c (!a)) := by
  intro k
  have t := h (90+k)
  rw [add] at t
  exact (cycle t).2.2

theorem Live.returned (h : Live x a b c) (j : Nat) :
    Live (frame x (180*j)) a b c := by
  induction j with
  | zero => rw [Nat.mul_zero,frame_zero];exact h
  | succ j ih =>
    rw [Nat.mul_succ,frame_add,show (180:Nat)=90+90 by rfl,frame_add]
    have u := ih.advance.advance
    cases a <;> cases b <;> cases c <;> exact u

end

variable (a b c : Bool) (tail : Row)

theorem inputs : row a b c tail 1=a ∧ row a b c tail 56=b ∧ row a b c tail 78=c :=
  selected a b c

theorem only (u v w : Bool) (i : Int) (h : i≠1) (k : i≠56) (l : i≠78) :
    row a b c tail i=row u v w tail i := by
  simp only [row,shift,base]
  split
  · rfl
  split
  · exact (isolated a b c _ (by omega) (by omega) (by omega)).trans
      (isolated u v w _ (by omega) (by omega) (by omega)).symm
  rfl

theorem exterior (i : Int) (h : 698≤i) : row a b c tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem installed (n : Nat) :
    Held (base a b c tail) (plain n) 710 (start a b c) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (plain n) (plain k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (plain k) (plain n) i
      (by rw [plain,List.length_replicate];unfold k;omega) hi
    rw [← add] at u v
    rw [Nat.add_comm k n] at v
    rw [base,if_pos hi,west]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem active (j : Nat) :
    Live (epoch (base a b c tail) j) a (bit a b j) (bit (!a) c j) := by
  unfold epoch
  induction j with
  | zero =>
    intro k
    have t := installed a b c tail (225+k)
    rw [add] at t
    exact t.pass (safePlain 225) (loaded a b c)
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,frame_add]
    exact ih.advance

theorem periodic : eventuallyRepeats (row a b c tail) := by
  apply half_period (13*315) (13*225) 1710 (-12-19*315) (by decide)
  intro i l
  let k := i+12+19*315
  have neg : k<0 := by unfold k;omega
  have u := (active a b c tail 1).left k neg
  have v := (active a b c tail 0).left k neg
  rw [epoch,frame] at u v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

end Rule30.DrumEast.Lamp.Three

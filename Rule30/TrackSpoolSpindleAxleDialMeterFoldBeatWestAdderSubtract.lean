import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderJointCarry

/-!
Discard only the final carry before testing zero. This enables
subtraction modulo 2^n and an equality comparison on two live words.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Commands (Op)
set_option maxRecDepth 5600
set_option maxHeartbeats 2450000

def short : Word → List Op
  | [] => []
  | p::w => if w=[] then flush else word (select p w) ++ short w
def digits (x : Row) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (result x t).toNat+2*digits x (t+6) n
def reverseOperand (w : Word) := w.map (fun p=>(p.1,!p.2))
def openWord (w : Word) := word (now w true,now w true)

variable {x : Row} {l : List Op} {w : Word} {t : Nat} {b h c : Bool}

theorem shortLength (w : Word) : (short w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    by_cases e : w=[]
    · subst w;rfl
    rw [short,if_neg e,List.length_append,(table _ false false).1,ih,List.length_cons]
    omega

theorem Slot.shortScan (g : Slot x t (short w++l) (entry (now w c) h)) (ne : w≠[]) :
    total w c=digits x t w.length+2^w.length*(final c w).toNat ∧
    Slot x (t+6*w.length) l (entry false (h || decide (digits x t w.length≠0))) := by
  induction w generalizing t h c with
  | nil => exact absurd rfl ne
  | cons p w ih =>
    rw [List.length_cons,digits,arithmetic,final]
    rw [short,now] at g
    rw [g.raw.1]
    by_cases e : w=[]
    · subst w
      rw [if_pos rfl] at g
      have z := Slot.exec (f:=(false,false)) g
      constructor
      · simp [total,first,second,number,final,digits]
      rw [nonzero,List.length_nil,digits]
      simpa [atBit] using z
    rw [if_neg e,List.append_assoc] at g
    have f := g.exec
    rw [command] at f
    obtain ⟨a,d⟩ := ih f e
    rw [a,nonzero,←Bool.or_assoc,show t+6*(w.length+1)=t+6+6*w.length by omega]
    refine ⟨?_,d⟩
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_comm (2^w.length) 2,Nat.mul_assoc 2 (2^w.length)]
    omega

theorem digits_bound (x : Row) (t n : Nat) : digits x t n<2^n := by
  induction n generalizing t with
  | zero => simp [digits]
  | succ n ih =>
    have a : (result x t).toNat≤1 := by cases result x t <;> decide
    have z := ih (t+6)
    rw [digits,Nat.pow_succ]
    omega

theorem complement (w : Word) :
    (reverseOperand w).length=w.length ∧
    total (reverseOperand w) true+second w=first w+2^w.length := by
  refine ⟨List.length_map _,?_⟩
  simp only [total,first,second,reverseOperand]
  induction w with
  | nil => decide
  | cons p w ih =>
    have f : p.2.toNat+(!p.2).toNat=1 := by cases p.2 <;> decide
    simp only [List.map_cons,number,List.length_cons,Nat.pow_succ,show true.toNat=1 by rfl] at *
    omega

theorem Slot.subtraction (g : Slot x t (openWord (reverseOperand w)++(short (reverseOperand w)++l))
    (entry false false)) (ne : w≠[]) :
    let n := w.length
    let a := first w
    let d := second w
    digits x (t+6) n=(if a<d then 2^n+a-d else a-d) ∧
    Slot x (t+6+6*n) l (entry false (decide (a≠d))) := by
  have f := Slot.exec (f:=(now (reverseOperand w) true,now (reverseOperand w) true)) g
  change Slot x (t+6) (short (reverseOperand w)++l) (entry (now (reverseOperand w) true) false) at f
  have q : reverseOperand w≠[] := by
    intro z
    have y := (complement w).1
    rw [z,List.length_nil] at y
    exact ne (List.length_eq_zero_iff.mp y.symm)
  obtain ⟨a,b⟩ := f.shortScan q
  obtain ⟨r,e⟩ := complement w
  rw [r] at a b
  have m : first w<2^w.length := bound _ _
  have k : second w<2^w.length := bound _ _
  have g0 := digits_bound x (t+6) w.length
  have p : digits x (t+6) w.length=
      (if first w<second w then 2^w.length+first w-second w else first w-second w) := by
    cases z : final true (reverseOperand w) <;> rw [z] at a
    · simp at a
      rw [if_pos (by omega)]
      omega
    · simp at a
      rw [if_neg (by omega)]
      omega
  have d : decide (digits x (t+6) w.length≠0)=decide (first w≠second w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [p]
    split <;> omega
  rw [Bool.false_or,d] at b
  exact ⟨p,b⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint

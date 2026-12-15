import Rule30.DoubleTapeByteClock

/-! A single orbit transfers an arbitrary number of units between
two geometric magnitudes. Every positive step restores the whole
106-cell program. The zero flag launches a signed byte update. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
open Ruler

def offset (w : Nat) := originOf (factor*w)

def load (n : Nat) (p a b c d e f g h : Bool) : Row := fun j =>
  if j<128 then (bottom p g h).testBit (j-94).toNat else
  if j<180 then (extra p d e f).testBit (j-128).toNat else input (factor*n) p a b c j

def machine (w l n : Nat) (p a b c d e f g h : Bool) : Row := fun j =>
  if j<offset w+94 then clear (stock 0) (leftCell (512*(factor*l))) j
  else load n p a b c d e f g h (j-offset w)

structure Tape (x : Row) (o : Int) (l n : Nat) (p a b c d e f g h : Bool) : Prop where
  left : Bank x (512*(factor*l))
  right : Ready (shift x o) (factor*n) p a b c d e f g h
  apart : leftCell (512*(factor*l))+1<o+94

variable {x : Row} {o : Int} {w l m n : Nat} {p a b c d e f g h : Bool}

theorem load.ready (n : Nat) (p a b c d e f g h : Bool) :
    Ready (load n p a b c d e f g h) (factor*n) p a b c d e f g h := by
  refine ⟨⟨(input.ready (factor*n) p a b c).copy ?_,?_⟩,?_⟩
  · intro j hj
    rw [load,if_neg (by omega),if_neg (by omega)]
  · intro i hi
    rw [load,if_neg (by omega),if_pos (by omega),
      show ((128:Int)+↑i-128).toNat=i by omega]
  intro i hi
  rw [load,if_pos (by omega),show ((94:Int)+↑i-94).toNat=i by omega]

theorem machine.ready (w l n : Nat) (p a b c d e f g h : Bool) (le : l≤w) :
    Tape (machine w l n p a b c d e f g h) (offset w) l n p a b c d e f g h := by
  have apart : leftCell (512*(factor*l))+1<offset w+94 := by
    have scaled := Nat.mul_le_mul_left factor le
    unfold leftCell offset originOf
    omega
  refine ⟨(Bank.install (x:=stock 0) (fun _ _ => rfl)).copy ?_,
    (load.ready n p a b c d e f g h).copy ?_,apart⟩
  · intro j hi
    exact if_pos (by omega)
  intro j hi
  rw [shift,machine,if_neg (by omega),Int.add_sub_cancel]

theorem Tape.run (s : Tape x o l n p a b c d e f g h) (le : m≤n) :
    Tape (Rule30.run x (period*m)) (o+↑(period*m:Nat)) (l+m) (n-m) p a b c d e f g h := by
  have time : period*m=1034240*(factor*m) := Nat.mul_assoc _ _ _
  have left := s.left.grow (512*(factor*m))
  rw [show 2020*(512*(factor*m))=period*m by omega,←Nat.mul_add,←Nat.mul_add] at left
  have right := s.right.restore le
  have eq : frame (shift x o) (period*m)=shift (Rule30.run x (period*m)) (o+↑(period*m:Nat)) := by
    funext j
    rw [move,shift,frame,shift,Int.add_assoc]
  rw [eq] at right
  have gap := s.apart
  refine ⟨left,right,?_⟩
  rw [Nat.mul_add]
  unfold leftCell at *
  omega

theorem Tape.sample (s : Tape x o l n p a b c d e f g h) (le : m≤n) :
    let t := period*m
    let y := Rule30.run x t
    let z := shift y (o+t)
    let hit := frame z 1 200
    Tape y (o+t) (l+m) (n-m) p a b c d e f g h ∧
    y 200=decide (l+m≠0) ∧ hit=decide (m=n) ∧
    old z=number a b c d e f g h ∧ new z=(old z+addend p hit)%256 := by
  have now := s.run le
  obtain ⟨u,v,r⟩ := now.right.command
  have pos : factor≠0 := by decide
  refine ⟨now,now.left.test.trans (decide_eq_decide.mpr ?_),
    v.trans (decide_eq_decide.mpr ?_),u,r⟩
  · simp [Nat.mul_eq_zero,pos]
  simp only [Nat.mul_eq_zero,pos,false_or]
  omega

theorem Tape.leftWrite (s : Tape x o l n p a b c d e f g h) (lt : m<l) :
    let j := leftCell (512*(factor*m))
    x j=true ∧ Tape (clear x j) o m n p a b c d e f g h := by
  have room := s.apart
  have small := Nat.mul_lt_mul_of_pos_left lt (show 0<factor by decide)
  obtain ⟨u,v⟩ := s.left.shorten (d:=512*(factor*m)) (by omega)
  refine ⟨u,v,s.right.copy ?_,by unfold leftCell at *;omega⟩
  intro i hi
  rw [shift,clear,if_neg (by unfold leftCell at *;omega)]
  rfl

theorem Tape.rightWrite (s : Tape x o l n p a b c d e f g h) (lt : m<n) :
    let j := site (factor*m)+o
    x j=true ∧ Tape (clear x j) o l m p a b c d e f g h := by
  have room := s.apart
  have small := Nat.mul_lt_mul_of_pos_left lt (show 0<factor by decide)
  obtain ⟨u,v⟩ := s.right.shorten small
  have eq : shift (clear x (site (factor*m)+o)) o=clear (shift x o) (site (factor*m)) := by
    funext j
    simp only [shift,clear,Int.add_left_inj]
  rw [←eq] at v
  refine ⟨u,s.left.copy ?_,v,room⟩
  intro j hi
  exact if_neg (by unfold site;omega)

theorem machine.run (w l n : Nat) (p a b c d e f g h : Bool) (le : l≤w)
    (m : Nat) (hi : m≤n) :
    let t := period*m
    let y := Rule30.run (machine w l n p a b c d e f g h) t
    let z := shift y (offset w+t)
    let hit := frame z 1 200
    Tape y (offset w+t) (l+m) (n-m) p a b c d e f g h ∧
    y 200=decide (l+m≠0) ∧ hit=decide (m=n) ∧
    old z=number a b c d e f g h ∧ new z=(old z+addend p hit)%256 :=
  (machine.ready w l n p a b c d e f g h le).sample hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte

import Rule30.DoubleTapeProbeControl
import Rule30.TransitFrontRays

/-! The low bank extends to a clock of unbounded age. A finite piece
of its past can be installed next to an independent eastern distance.
At each opening the entire lower half-line has advanced by one age. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def zero := clearEast (init false 0 false 0)
def age (a : Nat) := frame zero (duration a)
def load (a n : Nat) : Row := fun j =>
  if j<11 then age a j else init false 0 false n j
def edge (a : Nat) : Int := -6-2*↑(duration a)
def low (x : Row) := (8-Bank.read x)%8

structure Live (x : Row) (a n : Nat) : Prop where
  stored : Stored x false n
  past : clearEast x=age a

variable {x : Row} {a n i : Nat}

theorem zero.west (j : Int) (lo : j< -10) : zero j=false := by
  rw [zero,clearEast,if_pos (by omega),init,row,if_pos (by omega),if_pos lo]

theorem zero.edge : Center.Edge zero (-6) := by
  refine ⟨by decide,?_⟩
  intro j hi
  by_cases l : j< -10
  · exact zero.west _ l
  rw [zero,clearEast,if_pos (by omega),init,row,if_pos (by omega),if_neg l]
  exact (show ∀ i : Fin 4, (code false 0 false).testBit i.val=false by decide)
    ⟨(j+10).toNat,by omega⟩

theorem zero.east (j : Int) (lo : -2≤j) : zero j=seed false j := by
  rw [zero,clearEast,seed]
  split
  · rw [init,row,if_neg (by omega),if_pos (by omega),seed,if_pos (by omega)]
  rfl

theorem age.east (a : Nat) (j : Int) (lo : -2≤j) : age a j=seed false j := by
  rw [age,Ruler.same zero.east _ _ lo,seed.recover false a _ lo]

theorem age.add (a i : Nat) : frame (age a) (duration i)=age (a+i) := by
  rw [age,age,←Ruler.add,duration,duration,duration,Nat.mul_add]

theorem age.edge (a : Nat) : Center.Edge (age a) (edge a) := by
  have e := zero.edge.after (duration a)
  constructor
  · rw [age,frame,Counter.edge,show -6-2*↑(duration a)+↑(duration a)= -6-(duration a:Int) by omega]
    exact e.1
  intro j hi
  exact e.2 _ (by unfold Counter.edge at hi;omega)

theorem load.live (a n : Nat) : Live (load a n) a n := by
  have eq : high (load a n)=high (init false 0 false n) := by
    funext j
    rw [high,high]
    split
    · rfl
    rw [load,if_neg (by omega)]
  refine ⟨⟨?_,eq.symm ▸ (init.ready false 0 false n).1.2⟩,?_⟩
  · intro i hi
    rw [load,if_pos (by omega),age.east _ _ (by omega),seed,if_pos (by omega),
      show ((-2:Int)+↑i+2).toNat=i by omega]
  funext j
  rw [clearEast]
  split
  · exact if_pos (by omega)
  rw [age.east _ _ (by omega),seed,if_neg (by omega)]

theorem load.marker (a n : Nat) (j : Int) :
    load a n j=(age a j ^^ decide (j=index n)) := by
  by_cases hi : j<11
  · rw [load,if_pos hi,decide_eq_false (by unfold index;omega),Bool.xor_false]
  rw [load,if_neg hi,init,row.tail _ _ _ _ (by omega),age.east _ _ (by omega),
    seed,if_neg hi]

theorem start (n : Nat) : Live (init false 0 false n) 0 n := by
  refine ⟨(init.ready ..).1,?_⟩
  rw [age,show duration 0=0 by rfl,Ruler.origin,zero]
  funext j
  rw [clearEast,clearEast]
  split
  · rw [init,init,row,row]
    split
    · rfl
    rfl
  rfl

theorem Live.west (h : Live x a n) (j : Int) (hi : j<11) : x j=age a j :=
  (show clearEast x j=x j from if_pos hi).symm.trans (congrFun h.past _)

theorem Live.edge (h : Live x a n) : Center.Edge x (edge a) := by
  have e := age.edge a
  have hi : Counter.edge a<11 := by unfold Counter.edge;omega
  exact ⟨(h.west _ hi).trans e.1,fun j l => (h.west _ (by omega)).trans (e.2 _ l)⟩

theorem Live.advance (h : Live x a n) (le : i≤n) :
    Live (frame x (duration i)) (a+i) (n-i) := by
  refine ⟨h.stored.advance le,?_⟩
  funext j
  rw [clearEast]
  split
  · rename_i hi
    rw [h.stored.west le _ (Nat.le_refl _) j hi,h.past,age.add]
  rw [age.east _ _ (by omega),seed,if_neg (by omega)]

theorem Live.bank (h : Live x a n) :
    ∃ d b, Ready x false d b n ∧ amount d b=7*a%8 := by
  obtain ⟨d,b,v,w⟩ := (init.ready false 0 false (a+n)).advance (i:=a) (by omega)
  have t := (start (a+n)).advance (i:=a) (by omega)
  rw [Nat.zero_add] at t
  refine ⟨d,b,⟨h.stored,?_⟩,?_⟩
  · intro j hi
    rw [h.west _ (by omega),←t.west _ (by omega)]
    exact v.2 _ hi
  rwa [show amount 0 false=0 by rfl,show delta false=7 by rfl,Nat.zero_add] at w

theorem Live.low (h : Live x a n) : low x=a%8 := by
  obtain ⟨_,_,v,w⟩ := h.bank
  rw [Counter.low,v.read,w]
  omega

theorem Live.contact (h : Live x a n) :
    frame x 11 0=decide (n=0) ∧
    value (frame x 16)=(7*a+if n=0 then 0 else 3)%4 ∧
    frame x 17 (-9)=decide ((a+if n=0 then 0 else 1)%4=0) := by
  obtain ⟨d,b,v,w⟩ := h.bank
  obtain ⟨_,s,y,z⟩ := v.program (i:=0) (by omega)
  simp only [show duration 0=0 by rfl,Ruler.origin,show 0=n ↔ n=0 by omega] at s y z
  rw [v.low.read] at y
  unfold amount at w
  have eq : value (frame x 16)=(7*a+if n=0 then 0 else 3)%4 := by omega
  refine ⟨s,eq,?_⟩
  rw [show 17=16+1 by decide,Ruler.add]
  rw [eq,Bool.xor_false] at z
  change wire (frame x 16)=_
  rw [z]
  apply decide_eq_decide.mpr
  split <;> omega

theorem Live.carry (h : Live x a (n+1)) :
    value (frame x 64640)=value (frame x 16) ∧
    frame x 64640 (-10)=(frame x 16 (-10) ^^ frame x 17 (-9)) := by
  obtain ⟨_,_,v,_⟩ := h.bank
  have t := v.write.2.2
  refine ⟨t.low.read,?_⟩
  rw [show 17=16+1 by decide,Ruler.add]
  exact t.high

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter

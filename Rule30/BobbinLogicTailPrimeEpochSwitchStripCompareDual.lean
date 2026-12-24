import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceGate

/-! A linear input with two independent four-cell records on blank
exteriors. Both records use the same code and only their native phase
distinguishes the operands. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

def left (a : Nat) := 4*a+5

def right (b : Nat) := 4*b+7

def base := header (word (literal false) 0)

def put (x : Row) (t : Nat) (p : Bool) : Row := fun i =>
  if i=site t ∨ i=site t-1 then true else
  if i=site t-2 then false else
  if i=site t-3 then p else x i

def input (a b : Nat) (p q : Bool) := put (put base (left a) p) (right b) q

def nibble (x : Row) (i : Int) := (x i,x (i-1),x (i-2),x (i-3))

def marked (x : Row) (t : Nat) (p : Bool) :=
  agrees x base (site t+1) ∧ nibble x (site t)=(true,true,false,p)

theorem after (x : Row) (t : Nat) (p : Bool) (i : Int)
    (l : i<site t-3 ∨ site t<i) : put x t p i=x i := by
  rw [put,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem stored (x : Row) (t : Nat) (p : Bool) :
    nibble (put x t p) (site t)=(true,true,false,p) := by
  unfold nibble put
  simp only [if_pos (show site t=site t ∨ site t=site t-1 by omega),
    if_pos (show site t-1=site t ∨ site t-1=site t-1 by omega),
    if_neg (show ¬(site t-2=site t ∨ site t-2=site t-1) by omega),
    if_neg (show ¬(site t-3=site t ∨ site t-3=site t-1) by omega),
    if_neg (show site t-3≠site t-2 by omega),if_pos rfl]
  simp

theorem leftRecord (a b : Nat) (p q : Bool) :
    nibble (input a b p q) (site (left a))=(true,true,false,p) := by
  have g (i : Int) (h : site (left a)-3≤i) (l : i≤site (left a)) :
      input a b p q i=put base (left a) p i :=
    after _ _ _ _ (by unfold site left right at *;omega)
  rw [nibble,g _ (by omega) (by omega),g _ (by omega) (by omega),
    g _ (by omega) (by omega),g _ (by omega) (by omega)]
  exact stored _ _ _

theorem rightRecord (a b : Nat) (p q : Bool) :
    nibble (input a b p q) (site (right b))=(true,true,false,q) :=
  stored _ _ _

theorem earliestLeft (a b : Nat) (p q : Bool) (l : a≤b) :
    marked (input a b p q) (left a) p := by
  refine ⟨?_,leftRecord _ _ _ _⟩
  intro i h
  rw [input,after _ _ _ _ (by unfold site left right at *;omega),after _ _ _ _ (by omega)]

theorem earliestRight (a b : Nat) (p q : Bool) (l : b<a) :
    marked (input a b p q) (right b) q := by
  refine ⟨?_,rightRecord _ _ _ _⟩
  intro i h
  rw [input,after _ _ _ _ (by omega),after _ _ _ _ (by unfold site left right at *;omega)]

theorem tails (a b : Nat) (p q : Bool) (i : Int)
    (l : i< -20-8*(↑(max a b):Int) ∨ -1<i) : input a b p q i=false := by
  rw [input,after _ _ _ _ (by unfold site right;omega),
    after _ _ _ _ (by unfold site left;omega),base,header]
  by_cases h : i< -2
  · rw [if_pos h]
    exact (westEdge (literal false) 0).2 _ (by omega)
  rw [if_neg h,decide_eq_false (by omega)]

theorem armedBase : armed base := ⟨rfl,rfl⟩

theorem enabled {x : Row} {t : Nat} {p : Bool} (h : marked x t p) : armed x := by
  rw [armed,h.1 _ (by unfold site;omega),h.1 _ (by unfold site;omega)]
  exact armedBase

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

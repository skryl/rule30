import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualLater

/-! The two records now each contain three independent literal bits.
Their addresses still depend only on the associated unary count. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool

def code (s p e r : Bool) : Six := (true,true,false,!p,e ^^ s,(!r) ^^ s)

def atSix (x : Row) (i : Int) : Six :=
  (x i,x (i-1),x (i-2),x (i-3),x (i-4),x (i-5))

def install (x : Row) (t : Nat) (s p e r : Bool) : Row := fun i =>
  if i=site t then true else if i=site t-1 then true else
  if i=site t-3 then !p else if i=site t-5 then (!r) ^^ s else
  if i=site t-4 then e ^^ s else if i=site t-2 then false else x i

def tick (s : Bool) (a : Nat) := 16*a+(if s then 15 else 9)

def input (a b : Nat) (p e r q f u : Bool) :=
  install (install base (tick false a) false p e r) (tick true b) true q f u

def holds (x : Row) (s : Bool) (a : Nat) (p e r : Bool) :=
  agrees x base (site (tick s a)+1) ∧ atSix x (site (tick s a))=code s p e r

theorem out (x : Row) (t : Nat) (s p e r : Bool) (i : Int)
    (l : i<site t-5 ∨ site t<i) : install x t s p e r i=x i := by
  rw [install,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem packed (x : Row) (t : Nat) (s p e r : Bool) :
    atSix (install x t s p e r) (site t)=code s p e r := by
  unfold atSix code install
  generalize site t=z
  simp;omega

theorem aRecord (a b : Nat) (p e r q f u : Bool) :
    atSix (input a b p e r q f u) (site (tick false a))=code false p e r := by
  have g (i : Int) (h : site (tick false a)-5≤i) (l : i≤site (tick false a)) :
      input a b p e r q f u i=install base (tick false a) false p e r i :=
    out _ _ _ _ _ _ _ (by simp only [site,tick,Bool.false_eq_true,ite_false,ite_true] at *;omega)
  rw [atSix,g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega),
    g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega)]
  exact packed _ _ _ _ _ _

theorem bRecord (a b : Nat) (p e r q f u : Bool) :
    atSix (input a b p e r q f u) (site (tick true b))=code true q f u :=
  packed _ _ _ _ _ _

theorem aFirst (a b : Nat) (p e r q f u : Bool) (l : a≤b) :
    holds (input a b p e r q f u) false a p e r := by
  refine ⟨?_,aRecord _ _ _ _ _ _ _ _⟩
  intro i h
  rw [input,out _ _ _ _ _ _ _ (by simp [site,tick] at *;omega),out _ _ _ _ _ _ _ (by omega)]

theorem bFirst (a b : Nat) (p e r q f u : Bool) (l : b<a) :
    holds (input a b p e r q f u) true b q f u := by
  refine ⟨?_,bRecord _ _ _ _ _ _ _ _⟩
  intro i h
  rw [input,out _ _ _ _ _ _ _ (by omega),out _ _ _ _ _ _ _ (by simp [site,tick] at *;omega)]

theorem finite (a b : Nat) (p e r q f u : Bool) (i : Int)
    (l : i< -38-32*(↑(max a b):Int) ∨ -1<i) : input a b p e r q f u i=false := by
  rw [input,out _ _ _ _ _ _ _ (by simp [site,tick];omega),
    out _ _ _ _ _ _ _ (by simp [site,tick];omega),base,header]
  by_cases h : i< -2
  · rw [if_pos h]
    exact (westEdge (literal false) 0).2 _ (by omega)
  rw [if_neg h,decide_eq_false (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

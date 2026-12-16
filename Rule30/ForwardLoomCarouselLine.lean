import Rule30.ForwardLoomCarouselSource

/-! A single program indexed by space. Its successive windows reuse
the two surviving generated answers. A prefix of any desired length
can be installed without knowing any later raw input. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Routing.Op (Pins LeftEq preserve)

def stride (d : Nat) := latency d+1806
def stage (v : Row) (d : Nat) (i : Int) := source v d (i+1) ++ (gate ++ erase)
def boot (v : Row) (d : Nat) (i : Int) :=
  source v d (i-1) ++ (turn ++ (source v d i ++ turn))
def ready (d : Nat) := latency d+71+latency d+71

def build (v : Row) (d : Nat) (i : Int) : Nat → Row
  | 0 => fun _ => false
  | n+1 => load (stage v d i) (build v d (i+1) n)

def deck (v : Row) (d : Nat) (i : Int) : Row := fun j =>
  if j<0 then build v d i ((-j).toNat+1) j else false

theorem stationCost (p : Pair) : cost (station p)=126 := by
  rw [station,cost.add,cost.add,sendCost,backCost];rfl

theorem routeCost (l : List Pair) : cost (route l)=126*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [route,cost.add,stationCost,ih,List.length_cons]
    omega

theorem passCost : cost pass=575 := by
  rw [pass,cost.add,sweep,routeCost,turnCost];rfl

theorem gateCost : cost gate=1767 := by
  simp only [gate,cost.add,passCost,solveCost]

theorem stageCost (v : Row) (d : Nat) (i : Int) : cost (stage v d i)=stride d := by
  rw [stage,cost.add,cost.add,gateCost,eraseCost,sourceCost];rfl

theorem bootCost (v : Row) (d : Nat) (i : Int) : cost (boot v d i)=ready d := by
  rw [boot,cost.add,cost.add,cost.add,sourceCost,sourceCost,turnCost,ready]
  omega

variable {x y : Row} {n : Nat}

theorem grouped {qs : List Nat} (g : qs.all guard=true) (h : Pins x n y) :
    Pins (batch qs x) (19*qs.length+n) (batch qs y) := by
  induction qs with
  | nil => simpa only [batch,List.length_nil,Nat.mul_zero,Nat.zero_add] using h
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at g
    rw [List.length_cons,show 19*(qs.length+1)+n=19+(19*qs.length+n) by omega]
    exact preserve (shielded g.1) (ih g.2)

theorem preserved (s : Code) (h : Pins x n y) :
    Pins (load s x) (19*cost s+n) (load s y) := by
  induction s with
  | nil => simpa only [load,cost,Nat.mul_zero,Nat.zero_add] using h
  | cons k s ih =>
    rw [cost,Nat.mul_add,Nat.add_assoc]
    exact grouped (safe k) ih

theorem retain (v : Row) (d : Nat) (i : Int) (h : Pins x n y) :
    Pins (load (stage v d i) x) (1+n) (load (stage v d i) y) := by
  have l := preserved (stage v d i) h
  rw [stageCost,stride] at l
  exact fun j b g => l j (by omega) g

theorem stable (v : Row) (d : Nat) (i : Int) (a b : Nat)
    (j : Int) (l : j<0) (u : -j≤↑a) (w : -j≤↑b) :
    build v d i a j=build v d i b j := by
  induction a generalizing b i j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [build,build]
      have h : Pins (build v d (i+1) a) (min a b) (build v d (i+1) b) :=
        fun _ z f => ih _ _ _ f (by omega) (by omega)
      exact retain v d i h _ (by omega) l

theorem installed (v : Row) (d : Nat) (i : Int) :
    LeftEq (deck v d i) (load (stage v d i) (deck v d (i+1))) := by
  intro j l
  rw [deck,if_pos l,build]
  have h : Pins (build v d (i+1) (-j).toNat) (-j).toNat (deck v d (i+1)) := by
    intro k a b
    rw [deck,if_pos b]
    exact stable _ _ _ _ _ _ b (by omega) (by omega)
  exact retain v d i h _ (by omega) l

end Rule30.ForwardLoom.Carousel

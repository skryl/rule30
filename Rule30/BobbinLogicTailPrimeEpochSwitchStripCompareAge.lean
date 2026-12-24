import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunchPath
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLoop
import Rule30.Cascade

/-! One generated register with blank exteriors. Each physical tick
increments its age in the frame of the east edge. At age zero a pair
of west-moving cells is exactly a zero selector and an alternating
operand forever. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

structure Source where
  base : Row
  west : ∀j : Nat,base (-3-↑j)=(200:Nat).testBit j
  east : ∀i,54<i → base i=false


def timer (s : Bool) : Source where
  base := Rule30.run (seed s) 35
  west := by
    intro j
    have g := congrFun (joined s) (j+1)
    rw [observation,Marker.slice,
      show (33:Int)-↑(35:Nat)-↑(j+1:Nat)= -3-↑j by omega] at g
    rw [g,Nat.add_comm,←Nat.testBit_shiftRight]
    cases s <;> rfl
  east := by
    intro i h
    have g := Cascade.ahead (seed s) 19
      (fun j hj => Launch.east _ _ (by omega)) 35 (54-i) (by omega)
    rw [Cascade.frame,show (19:Int)+↑(35:Nat)-(54-i)=i by omega] at g
    exact g

def literal (s : Bool) : Source where
  base := fun i => if i< -2 then (200:Nat).testBit (-3-i).toNat else
    if i= -2 then s else false
  west := by
    intro j
    rw [if_pos (by omega),show ((-3:Int)-(-3-↑j)).toNat=j by omega]
  east := by
    intro i h
    rw [if_neg (by omega),if_neg (by omega)]

def word (s : Source) (n : Nat) := Loop.frame (s.base) n (↑n)

def read (x : Row) (t : Nat) := Marker.slice x (-3) t

def gate (x : Row) (t : Nat) := (read x t 0,read x t 1)

def idle (t : Nat) := (false,decide (t%2=1))

def changed (x : Row) (t : Nat) := gate x t≠idle t

def hit (x : Row) := ∃t,changed x t

def first (x : Row) (t : Nat) := changed x t ∧ ∀j,j<t → ¬changed x j

theorem start (s : Source) : word s 0=s.base := by
  funext j
  simp [word,Loop.frame,Rule30.run]

theorem increment (s : Source) (n m : Nat) :
    Loop.frame (word s n) m (↑m)=word s (n+m) := by
  rw [word,Loop.compose,word,Int.natCast_add]

theorem installed (s : Source) :
    read (word s 0) 0=(200:Nat).testBit := by
  funext j
  rw [start,read,Marker.slice,Rule30.run,Int.natCast_zero,Int.sub_zero,s.west]

private theorem clock (t : Nat) :
    Marker.grow 200 t=(if t%2=1 then 222 else 200) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Marker.grow,ih]
    by_cases h : t%2=1
    · rw [if_pos h,if_neg (by omega)];rfl
    rw [if_neg h,if_pos (by omega)]
    rfl

theorem quiet (s : Source) (t : Nat) : gate (word s 0) t=idle t := by
  have g := installed s
  unfold read at g
  rw [gate,read,Marker.physical,g,Marker.packed,clock,idle]
  by_cases h : t%2=1
  · rw [if_pos h,decide_eq_true h];rfl
  rw [if_neg h,decide_eq_false h];rfl


private theorem leftStep (x : Row) (z : Int)
    (a : x z=true) (b : ∀i,i<z → x i=false) :
    Loop.frame x 1 1 (z-2)=true ∧ ∀i,i<z-2 → Loop.frame x 1 1 i=false := by
  constructor
  · change Rule30.step x (1+(z-2))=true
    rw [Rule30.step,show 1+(z-2)+1=z by omega,a,b _ (by omega),b _ (by omega)]
    rfl
  intro i h
  change Rule30.step x (1+i)=false
  rw [Rule30.step,b _ (by omega),b _ (by omega),b _ (by omega)]
  rfl

theorem westEdge (s : Source) (n : Nat) :
    let z : Int := -10-2*↑n
    word s n z=true ∧ ∀i,i<z → word s n i=false := by
  induction n with
  | zero =>
    let x := word s 0
    have g (j : Nat) : x (-3-↑j)=(200:Nat).testBit j := by
      simpa only [read,Marker.slice,Rule30.run,Int.natCast_zero,Int.sub_zero] using
        congrFun (installed s) j
    refine ⟨g 7,?_⟩
    intro i h
    change x i=false
    rw [show i= -3-↑(-3-i).toNat by omega,g]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 200<2^8)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    dsimp only
    rw [←increment,show (-10:Int)-2*↑(n+1:Nat)= -10-2*↑n-2 by omega]
    exact leftStep _ _ a b

theorem blank (s : Source) (n : Nat) (i : Int) (h : 54<i) : word s n i=false := by
  have g := Cascade.ahead s.base 54 s.east n (54-i) (by omega)
  rw [Cascade.frame,show (54:Int)+↑n-(54-i)=↑n+i by omega] at g
  exact g

theorem unique (s q : Source) (n m : Nat) (h : word s n=word q m) : n=m := by
  obtain ⟨a,b⟩ := westEdge s n
  obtain ⟨u,v⟩ := westEdge q m
  rw [h] at a b
  rcases Nat.lt_trichotomy n m with l|l|l
  · rw [b _ (by omega)] at u;contradiction
  · exact l
  rw [v _ (by omega)] at a;contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

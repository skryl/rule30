import Rule30.ForwardLoomRatioCut

/-! Local Queue outputs. The literal tap gives the head and the
selected lower neighbor gives a configured value on a legal moving launch. This
does not decide which times and sites are launches. -/
namespace Rule30.ForwardLoom.Glass
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch formula)

abbrev Rule := Nat → Bool → Bool

def read (x : Row) (p : Int) := (x p,x (if x p then p-1 else p-2))
def slot (c : Clock) (i : Nat) := c.tap (3*i+1)
def ticks (c : Clock) (i : Nat) (s : Bool) := c.P*launch (3*i) [s]

def set (x : Row) (p : Int) (t : Nat) (b : Bool) : Row := fun i =>
  if i<p then bit (47+(i-p)) else
  if i=p ∧ frame x t p≠b then !(x i) else x i

theorem above (x : Row) (p : Int) (t : Nat) (b : Bool) (i : Int) (l : p<i) :
    set x p t b i=x i := by
  rw [set,if_neg (by omega),if_neg (by omega)]

theorem fixed (x : Row) (p : Int) (t : Nat) (b : Bool) :
    frame (set x p t b) t p=b := by
  by_cases u : frame x t p=b
  · rw [←u,Ruler.same (a:=p)]
    intro i l
    rw [set,if_neg (by omega),if_neg (by simp)]
    omega
  have d : Rightmost (set x p t b) x p := by
    refine ⟨?_,above x p t b⟩
    rw [set,if_neg (by omega),if_pos ⟨rfl,u⟩]
    simp
  rw [Bool.eq_not_of_ne (Ruler.front d t).1,Bool.eq_not_of_ne u,Bool.not_not]

theorem higher (x : Row) (p : Int) (t : Nat) (b : Bool) (k : Nat) (i : Int) (l : p<i) :
    frame (set x p t b) k i=frame x k i :=
  Ruler.same (a:=i) (fun j g => above _ _ _ _ _ (by omega)) k _ (Int.le_refl _)

theorem moved {x y : Row} {p : Int} {t u : Nat}
    (a : ∀j≥p+1,y j=x j) (d : frame x t p≠frame x u p) :
    frame y t p≠frame y u p := by
  by_cases h : y p=x p
  · have z : ∀j≥p,y j=x j := by
      intro j l
      by_cases e : p=j
      · rw [←e,h]
      exact a _ (by omega)
    rw [Ruler.same z _ _ (Int.le_refl _),Ruler.same z _ _ (Int.le_refl _)]
    exact d
  have z : Rightmost y x p := ⟨h,fun j l => a _ (by omega)⟩
  rw [Bool.eq_not_of_ne (Ruler.front z t).1,Bool.eq_not_of_ne (Ruler.front z u).1]
  simp [d]

variable (f : Rule) (c : Clock) (i : Nat)

def turn := set c.x (slot c i) (ticks c i true) true
def first := set (turn c i) (slot c i-1) (ticks c i true) (f i true)
def prepared := set (first f c i) (slot c i-2) (ticks c i false) (f i false)

theorem base : Base (prepared f c i) (slot c i-2) 47 := by
  intro j h
  rw [prepared,set,if_pos h]

theorem keep (j : Int) (l : slot c i+1≤j) : prepared f c i j=c.x j := by
  rw [prepared,above _ _ _ _ _ (by omega),first,above _ _ _ _ _ (by omega),
    turn,above _ _ _ _ _ (by omega)]

theorem one : frame (prepared f c i) (ticks c i true) (slot c i)=true := by
  rw [prepared,higher _ _ _ _ _ _ (by omega),first,higher _ _ _ _ _ _ (by omega),
    turn,fixed]

theorem zeroHead : frame (prepared f c i) (ticks c i false) (slot c i)=false := by
  have e : launch (3*i) [true]=launch (3*i) [false]+2^(3*i+1) := by
    rw [formula,formula,Nat.pow_succ]
    change 2^(3*i)*7=2^(3*i)*5+2^(3*i)*2
    omega
  have d : frame c.x (ticks c i true) (slot c i)≠frame c.x (ticks c i false) (slot c i) := by
    rw [ticks,e]
    exact (c.front _ _).1
  have a := moved (keep f c i) d
  rw [one] at a
  exact Bool.eq_false_iff.mpr (Ne.symm a)

theorem result (s : Bool) :
    read (frame (prepared f c i) (ticks c i s)) (slot c i)=(s,f i s) := by
  cases s
  · rw [read,zeroHead,if_neg Bool.false_ne_true,prepared,fixed]
  rw [read,one,if_pos rfl,prepared,higher _ _ _ _ _ _ (by omega),first,fixed]

end Rule30.ForwardLoom.Glass

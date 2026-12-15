import Rule30.CompassGrowthCounterRatesJointLate

/-!
Two disjoint launch regions. The upper amount sends a leftward
front. The lower amount prepares an independent rightward
discrepancy. Their relative arrival times will settle the verdict.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit Wave flightTime)
open Center (word_bit)
open Center.Reverse (word short)
open Quick.Seven.Library.Steer.Back (repair restore)

def change (x : Nat) := 286*x+55
def due (y : Nat) := 286*y+26
def head (y : Nat) : Int := 13+143*↑y
def right (x : Nat) : Int := 11-↑(change x)
def ether : Row := fun i => bit (12+i)
def stopRow := Growth.replace ether 11 true

def lower (x : Nat) := repair ether (change x) 11 stopRow
def upper (y : Nat) : Row := fun i =>
  if i<head y then ether i else decide (i<head y+3)
def seed (x y : Nat) : Row := fun i => if i<0 then lower x i else upper y i

theorem periodic (t : Nat) (j : Int) : run ether t j=bit (12+39*↑t+j) := by
  induction t generalizing j with
  | zero => simp [run,ether]
  | succ t ih =>
    rw [run,step,ih,ih,ih,show 12+39*↑t+(j-1)=12+39*↑t+j-1 by omega,
      show 12+39*↑t+(j+1)=12+39*↑t+j+1 by omega,Queue.Flare.tick]
    congr 1
    omega

variable (x y : Nat)

theorem high : Beacon.Armed stopRow 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i h
    change i<6 at h
    change stopRow i=bit (18+(i-6))
    rw [stopRow,Growth.replace,if_neg (by omega),ether]
    congr 1
    omega
  · decide +kernel
  decide +kernel

theorem under :
    run (lower x) (change x)=stopRow ∧
      ∀ t≤change x, ∀ i>right x+↑t, run (lower x) t i=run ether t i := by
  apply restore
  intro i l
  rw [stopRow,Growth.replace,if_neg (by omega),ether,periodic]
  apply Queue.Flare.same
  unfold change
  omega

theorem leftFront {t : Nat} (h : t≤change x) :
    Rightmost (run (lower x) t) (run ether t) (right x+↑t) := by
  refine ⟨?_,(under x).2 t h⟩
  intro e
  have u := Ruler.same (a:=right x+↑t) (x:=run (lower x) t) (y:=run ether t)
    (fun i l => by rcases show i=right x+↑t ∨ right x+↑t<i by omega with rfl|a; exact e; exact (under x).2 _ h _ a)
    (change x-t) _ (Int.le_refl _)
  rw [Ruler.frame,Ruler.frame,←run_add,←run_add,Nat.add_sub_of_le h,(under x).1,
    show right x+↑t+↑(change x-t:Nat)=11 by unfold right;omega,periodic] at u
  rw [Queue.Flare.same (j:=23) (by unfold change;omega)] at u
  contradiction

theorem above (t : Nat) {i : Int} (h : right x+↑t<i) :
    run (seed x y) t i=run (upper y) t i := by
  apply light_cone
  intro j l _
  rw [seed]
  split
  · rename_i a
    have b := (under x).2 0 (Nat.zero_le _) j (by omega)
    rw [run,run] at b
    rw [b,upper,if_pos (by unfold head;omega)]
  rfl

theorem incoming : Wave (upper y) (Queue.Flare.site (11*y+1)) 18 := by
  unfold Wave
  rw [show Queue.Flare.center (Queue.Flare.site (11*y+1)) 18=head y by
    unfold Queue.Flare.center Queue.Flare.site head;omega]
  constructor
  · intro i h
    rw [upper,if_pos h,ether]
    apply Queue.Flare.same
    unfold Queue.Flare.phase head
    omega
  have w : word (upper y) (head y) 5=7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<5
    · rw [word_bit _ _ l,upper,if_neg (by omega)]
      rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;>
        first | rw [decide_eq_true (by omega)]; rfl | rw [decide_eq_false (by omega)]; rfl
    have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7<2^5) p)]
  rw [w]
  decide

theorem before (t : Nat) {j : Int} (l : j<head y-↑(t/2)) :
    run (upper y) t j=run ether t j := by
  have a := ((incoming y).run t).1
  rw [a _ (by unfold Queue.Flare.center Queue.Flare.site;unfold head at l;omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.phase Queue.Flare.center Queue.Flare.site
  omega

theorem arrival : Queue.Flare.first (upper y) (due y) := by
  have a := (incoming y).signal (by unfold flightTime;omega)
  rwa [show flightTime (11*y+1)-18=due y by unfold flightTime due;omega] at a

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race

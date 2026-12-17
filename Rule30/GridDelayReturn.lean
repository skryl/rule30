import Rule30.GridDelayOctet

/-!
On the same finite initial row, the arithmetic and a chosen finite
part of the tape return. At these returns a second sequence of storage
rays lies entirely beyond the first computation's left edge. The cycle
bound depends on the input width but not on the encoded first word.
-/
namespace Rule30.Grid.DelayWord.Return
open Supply (row time)
open Increment (Digit)
open Transit.Front (Rays)
open Ruler (frame)

def bound (u v : Word) (k : Nat) :=
  Drift.arrival v k+37604*Order.units u.length+10

def depth (u v : Word) (k n : Nat) := 8+2*bound u v k+272*2^n
def period (u v : Word) (k n : Nat) :=
  Pulse.delay (Supply.extent u v k) (depth u v k n)

theorem sufficient (x u v : Word) (e : x.length=u.length) (k : Nat) :
    time x u v k+10≤bound u v k := by
  have b := number_bound x
  have c := (Order.sum x u e).1
  have d : limit x.length≤Order.units x.length := Nat.le_max_right _ _
  unfold time bound
  rw [e] at b c d ⊢
  omega

theorem positive (u v : Word) (k n : Nat) : 0<period u v k n := Nat.two_pow_pos _

theorem low (u v : Word) (k n : Nat) (a : Digit) (i : Nat) (l : i<n) :
    -↑(depth u v k n)≤Reservoir.tap a i := by
  have p : 2^i≤2^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)
  have b := (Reservoir.bounds a i).1
  unfold Reservoir.spacing at b
  unfold depth;omega

theorem cycle (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit)
    (t m : Nat) (i : Int) (l : -↑(depth u v k n)≤i) :
    frame (row x u v k a) (t+period u v k n*m) i=frame (row x u v k a) t i := by
  have h := Supply.blank x u v k a
  have p : Supply.extent x v k=Supply.extent u v k := by
    unfold Supply.extent Supply.width0;rw [e]
  rw [p] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Pulse.periodic h _ _ _ l).trans ih

def test (y : Row) (p i d : Nat) := decide (frame y (p*2^i) (-6-↑d)≠y (-6-↑d))
def address (y : Row) (p i : Nat) : Int :=
  -6-↑(Odometer.first (test y p i) (2*(p*2^i)))

theorem taps (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit) :
    Rays (row x u v k a) (period u v k n)
      (address (row x u v k a) (period u v k n)) := by
  intro i
  let y := row x u v k a
  let p := period u v k n
  let t := p*2^i
  have b : 0<t := Nat.mul_pos (positive ..) (Nat.two_pow_pos _)
  have west : Center.Edge y (-6) := Supply.edge _ _
  have f : test y p i (2*t)=true := by
    change decide (frame y t (-6-↑(2*t:Nat))≠y (-6-↑(2*t:Nat)))=true
    rw [frame,show -6-↑(2*t:Nat)+↑t= -6-↑t by omega,(west.after t).1,west.2 _ (by omega)]
    rfl
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (test y p i) (2*t)
  let r := Odometer.first (test y p i) (2*t)
  have w : test y p i r=true := by
    cases g : test y p i r
    · rw [←g,show r=2*t from last g,f]
    rfl
  refine ⟨of_decide_eq_true w,?_⟩
  intro j h
  by_cases l : -↑(depth u v k n)≤j
  · have z := cycle x u v e k n a 0 (2^i) _ l
    rwa [Nat.zero_add,Ruler.origin] at z
  have o : j< -6 := by unfold depth at l;omega
  change -6-↑r<j at h
  have g : test y p i (-6-j).toNat=false := prior _ (by omega)
  rw [test,show -6-↑(-6-j).toNat=j by omega,decide_eq_false_iff_not,Decidable.not_not] at g
  exact g

theorem far (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit) (i : Nat) :
    let y := row x u v k a
    let p := period u v k n
    (-6:Int)-2*↑(p*2^i:Nat)≤address y p i ∧
      address y p i< -↑(depth u v k n)-(i:Int) := by
  let y := row x u v k a
  let p := period u v k n
  have z := taps x u v e k n a
  have g : address y p 0< -↑(depth u v k n) := by
    apply Classical.byContradiction
    intro h
    have c := cycle x u v e k n a 0 (2^0) _ (Int.le_of_not_gt h)
    rw [Nat.zero_add,Ruler.origin] at c
    exact (z 0).1 c
  have f : address y p i≤address y p 0-(i:Int) := z.upper _
  have c := (Odometer.first_spec (test y p i) (2*(p*2^i))).1
  change -6-2*↑(p*2^i:Nat)≤address y p i ∧ address y p i< -↑(depth u v k n)-(i:Int)
  exact ⟨by unfold address;omega,by omega⟩

theorem virgin (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit) (i : Nat) :
    let y := row x u v k a
    let j := address y (period u v k n) i
    ∀ t≤time x u v k+10,frame y t (j+1)=false := by
  let y := row x u v k a
  have g : Center.Edge y (-6) := Supply.edge _ _
  have b := (far x u v e k n a i).2
  have f := sufficient x u v e k
  unfold depth at b
  dsimp only
  intro t l
  exact (g.after t).2 _ (by omega)

end Rule30.Grid.DelayWord.Return

import Rule30.FrontBoth

/-!
The answer determines the position of the leading difference at
every tick after launch. In ordinary coordinates both profiles
advance exactly 96 sites to the left every 390 ticks.
-/
namespace Rule30.Rotor.Front.Gate
open Ruler

def edge (t : Nat) : Int := t-↑(distance (t+9))

def location (m x y : Bool) (t : Nat) := edge t+offset (result m x y)

private theorem visible (m x y : Bool) (n r : Nat) (h : r<390) :
    Leftmost (frame (seed m x y) (1941+(390*n+r)))
      (frame ground (Front.date n r)) (site (result m x y) n r) := by
  let a := offset (result m x y)
  have q (j : Int) (l : j≤ -↑(depth r)) :
      frame (seed m x y) (1941+(390*n+r)) (j-486*n+a)=frame base r j := by
    have lo : j< -4750+↑(line r) := by
      have := (band h).1
      unfold line;omega
    have e := (launch m x y).corridor n h lo
    rw [move,shift,← add] at e
    exact e
  constructor
  · rw [site,background,q _ (by omega)];exact (boundary h).1
  intro i hi
  let j := i+486*n-a
  have l : j< -↑(depth r) := by unfold site at hi;unfold j a;omega
  rw [show i=j-486*n+offset (result m x y) by unfold j a;omega,
    background,q _ (by omega)]
  exact (boundary h).2 _ l

/-- Absolute sites and ordinary ticks, including every time between
two successive raw NAND outputs. -/
theorem moving (m x y : Bool) {t : Nat} (h : 1941≤t) :
    Leftmost (run (seed m x y) t) (run (frame ground 9) t) (location m x y t) := by
  let n := (t+9-1950)/390
  let r := (t+9-1950)%390
  have q := visible m x y n r (by unfold r;omega)
  rw [show 1941+(390*n+r)=t by unfold n r;omega,
    show Front.date n r=9+t by unfold Front.date n r;omega,add ground] at q
  have eq : site (result m x y) n r+t=location m x y t := by
    unfold site location edge distance n r;omega
  constructor
  · rw [← eq];exact q.1
  intro i hi
  have l := q.2 (i-t) (by omega)
  rw [frame,frame,Int.sub_add_cancel] at l
  exact l

theorem repeats (m x y : Bool) {t : Nat} (h : 1941≤t) :
    location m x y (t+390)=location m x y t-96 := by
  unfold location edge distance
  rw [show (t+390+9-1950)%390=(t+9-1950)%390 by omega]
  omega

/-- Observe a single designated site, the same site for all four
assignments. The XOR with a fixed background phase is the gate value. -/
theorem observe (m x y : Bool) {t : Nat} (h : 1941≤t) :
    (run (seed m x y) t (edge t) ^^ run (frame ground 9) t (edge t))=result m x y := by
  have q := moving m x y h
  unfold location offset at q
  cases b : result m x y
  · rw [b,if_neg (by decide)] at q
    rw [q.2 _ (by omega),Bool.xor_self]
  rw [b,if_pos rfl,Int.add_zero] at q
  exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ q.1

end Rule30.Rotor.Front.Gate

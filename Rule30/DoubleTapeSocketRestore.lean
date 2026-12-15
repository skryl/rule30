import Rule30.DoubleTapeSocketBody

/-! The same low pair and carry chain activate at every sampled
opening through zero. The geometric distance is independent of all
other loaded bits. A stationary selector runs below the whole body. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer prepared)
open Direction.Cascade (Digit)
set_option Elab.async false

def width (k : Nat) := 18+16*k
def scale (k : Nat) := 4^(width k/3)*2^(width k%3)
def period (k : Nat) := 129280*scale k

def Active (x : Row) (d : Digit) (ds : List Digit) (n : Nat) :=
  Timer x (scale ds.length*n) false true false ∧ Installed x d ds

def station (k : Nat) := floorRay k-9

def launch (d : Digit) (ds : List Digit) (n : Nat) :=
  Rhythm.mount (clear (template d ds) (marker (scale ds.length*n))) (station ds.length)

variable {x y : Row} {m n : Nat} {d : Digit} {ds : List Digit}

theorem scale.pos (k : Nat) : 0<scale k :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem template.returns (d : Digit) (ds : List Digit) :
    Returns (template d ds) (floorRay ds.length) (period ds.length) := by
  have h : Returns (template d ds) 184 129280 := by
    intro j hi
    rw [Ruler.same (template.top d ds) _ _ hi,template.top _ _ _ hi]
    exact prepared.returns _ _ _ 1 _ hi
  rw [period,scale,←Nat.mul_assoc,
    show floorRay ds.length=184-3*↑(width ds.length/3:Nat)-↑(width ds.length%3:Nat) by
      unfold floorRay width;omega]
  exact (Direction.Gapped.density h (by decide) (width ds.length/3)).deep (width ds.length%3)

theorem Active.copy (h : Active x d ds n) (e : ∀ i≥floorRay ds.length, y i=x i) :
    Active y d ds n :=
  ⟨h.1.copy (fun _ hi => e _ (by unfold floorRay;omega)),
    fun i lo hi => (e _ lo).trans (h.2 i lo hi)⟩

theorem launch.active (d : Digit) (ds : List Digit) (n : Nat) :
    Active (launch d ds n) d ds n := by
  have raw : Active (clear (template d ds) (marker (scale ds.length*n))) d ds n :=
    ⟨mark (template.top d ds) _,fun _ _ hi => if_neg (by unfold marker rightCell;omega)⟩
  exact raw.copy (fun _ hi => Rhythm.mount.high _ _ _ (by unfold station;omega))

theorem launch.core (d : Digit) (ds : List Digit) (n : Nat) :
    Rhythm.Core (launch d ds n) (station ds.length) :=
  Rhythm.mount.ready _ _

theorem Active.restore (h : Active x d ds n) (le : m≤n) :
    Active (frame x (period ds.length*m)) d ds (n-m) := by
  have lt := Nat.mul_le_mul_left (scale ds.length) le
  have live := h.1.remaining lt
  rw [←Nat.mul_sub] at live
  constructor
  · rw [period,Nat.mul_assoc];exact live
  intro i lo hi
  rw [h.2.trace h.1 _ (by unfold period;rw [Nat.mul_assoc];omega) i lo hi]
  have e := (template.returns d ds).repeatAt m 0 i lo
  rwa [Nat.add_zero,Ruler.origin] at e

theorem Active.shorten (h : Active x d ds n) (lt : m<n) :
    let j := marker (scale ds.length*m)
    x j=true ∧ Active (clear x j) d ds m := by
  obtain ⟨e,g⟩ := h.1.shorten (Nat.mul_lt_mul_of_pos_left lt (scale.pos ds.length))
  refine ⟨e,g,?_⟩
  intro i lo hi
  exact (if_neg (by unfold marker rightCell;omega)).trans (h.2 i lo hi)

/-- A second clock, between the macro-openings, counts down
modulo four on the actual low pair. -/
theorem Active.subclock (h : Active x d ds n) (i : Nat) (le : i≤scale ds.length*n) :
    value (frame x (129280*i))=(d.val+3*i)%4 := by
  rw [countdown h.1 i le,h.2.digit]

theorem Active.foreground (h : Active x d ds n) (le : m≤n) :
    let t := period ds.length*m
    let y := frame x t
    let hit := frame y 5911 200
    value y=d.val ∧ Direction.second (frame y 24)=1 ∧ hit=decide (m=n) ∧
      Direction.second (frame y 5922)=1-hit.toNat ∧
      value (frame y 5922)=(d.val+hit.toNat)%4 ∧
      frame y 5930 166=(hit && decide (d.val=3)) ∧ frame y 5930 167=true ∧
      Direction.Cascade.Train (frame y 5930) 166 ds := by
  have z := h.restore le
  have low := z.2.digit
  obtain ⟨a,b,c,f,_⟩ := unit z.1
  obtain ⟨g,guard⟩ := carry z.1 (z.2.ready z.1)
  rw [low] at f g
  have eq : scale ds.length*(n-m)=0 ↔ m=n := by
    rw [Nat.mul_eq_zero,or_iff_right (Nat.ne_of_gt (scale.pos _))];omega
  exact ⟨low,a,b.trans (decide_eq_decide.mpr eq),c,f,g,guard,z.2.train z.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer

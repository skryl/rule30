import Rule30.CompassChimeEvent

/-!
Preservation of intervening return dates after a one-cell comparison.
The only difficult case has the scan stop one level before the changed
record. Its unchanged latch is then low, disabling the lower test.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index state)
open Turn (near top)
open Ruler (frame)
open HeadContact (Stops)

theorem band {n j : Nat} (a : Turn.step (near j)≤n) (b : n<top (j+4)) :
    index n<j ∧ n.testBit j=true := by
  have p := Nat.two_pow_pos j
  rw [(Turn.close j).2.2.1] at a
  rw [top,Nat.pow_add] at b
  constructor
  · by_cases z : j≤index n
    · obtain ⟨m,u⟩ := (Gray.reached n j).mpr z
      have v := Nat.lt_of_mul_lt_mul_left
        (show 2^j*15<2^j*m by rw [←u];omega)
      have w := Nat.lt_of_mul_lt_mul_left
        (show 2^j*m<2^j*16 by rw [←u];omega)
      omega
    omega
  have e : n/2^j=15 := by
    have u := (Nat.le_div_iff_mul_le p).mpr a
    have v := (Nat.div_lt_iff_lt_mul p).mpr (show n<16*2^j by omega)
    omega
  rw [←Nat.zero_add j, Nat.testBit_add,e]
  decide

namespace Panel
variable (q : Panel)

theorem common {x y : Row} {r : Int} (e : Rightmost y x r)
    {i : Int} (h : r<i) (t : Nat) : frame y t i=frame x t i :=
  (Ruler.front e t).2 i h

theorem sameAction {x y : Row} {r : Int} (e : Rightmost y x r)
    {i : Int} (h : r≤i) (t u : Nat) :
    (frame y t i ^^ frame y u i)=(frame x t i ^^ frame x u i) := by
  by_cases z : r=i
  · rw [←z,Bool.eq_not_of_ne (Ruler.front e t).1,Bool.eq_not_of_ne (Ruler.front e u).1]
    exact (show ∀ a b : Bool, ((!a) ^^ (!b))=(a ^^ b) by decide) _ _
  have v : r<i := by omega
  rw [common e v,common e v]

theorem sameStop {n i : Nat} (h : i=index n) {x : Row} {r : Int}
    (e : Rightmost x (q.row n) r) (l : r<q.tap i) :
    Stops x q.source (q.distance i) := by
  have t := q.decreasing (show i<i+1 by omega)
  have f := q.contact (Nat.le_of_eq h) x (fun k p =>
    (e.2 k (by omega)).trans (q.early h k (by omega)))
  exact f.2.2.1.mpr ((e.2 _ l).trans ((q.early h _ t).trans (q.launch h).1))

theorem preserve {n j : Nat} (a : Turn.step (near j)≤n) (b : n<top (j+4))
    {x : Row} (e : Rightmost x (q.row n) (q.tap (j+1))) :
    ∀ t, q.event x t=q.event (q.row n) t := by
  obtain ⟨l,u⟩ := band a b
  have s := q.sameStop (rfl : index n=_) e (q.decreasing (by omega))
  have h : q.latch x (index n)=q.latch (q.row n) (index n) :=
    common e (q.decreasing (by omega : index n+1<j+1)) _
  have g : q.long x (index n)=q.long (q.row n) (index n) := by
    rw [long,long,h]
    by_cases z : index n+3≤j+1
    · have v : q.tap (j+1)≤q.tag (index n) := by
        by_cases y : index n+3=j+1
        · rw [Turn.Panel.tag,y];exact Int.le_refl _
        exact Int.le_of_lt (q.decreasing (by omega : index n+3<j+1))
      rw [reject,reject,sameAction e v]
    have r : n.testBit (index n)=false := by
      have f := Gray.control n _ (Nat.le_refl _)
      simpa using f
    rw [q.tentative rfl,Gray.record,r,show index n+1=j by omega,u];rfl
  intro t
  rw [q.exactEvent s,q.exactEvent (q.stop (rfl : index n=_)),deadline,deadline,g]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime

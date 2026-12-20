import Rule30.TrackSpoolSpindleWatchFourThirdHidden

/-!
One fresh physical control per 33 ticks. The arriving value is
always the previous output. The row supplies every future control
and all three diagnostic branches use the same downstream stock.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Third
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open StripPlan.Ring (Loaded parts)
set_option maxRecDepth 7500
set_option maxHeartbeats 6500000

abbrev Tape := Nat → Bool
def layout (w : Tape) : Nat → Part
  | 0 => adapter
  | i+1 => if i%2=0 then plate (w (i/2)) else meter
def Active (z : Row) (j : Int) (w : Tape) (i : Nat) (q : State) :=
  Port z j q ∧ Loaded z j (layout w) (2*i+1)
def Mid (z : Row) (j : Int) (w : Tape) (i : Nat) (q : State) (c : Bool) :=
  Triple z j q c ∧ Loaded z j (layout w) (2*i+2)
def amount (w : Tape) (i : Nat) (q : State) : Nat → State
  | 0 => q
  | n+1 => add (amount w i q n) (w (i+n))
def Orbit (z : Row) (j : Int) (w : Tape) (i : Nat) (q : State) :=
  ∀n,Active (frame z (33*n)) (j-↑(52*n:Nat)) w (i+n) (amount w i q n)

theorem positive (w : Tape) : StripPlan.Ring.Positive (layout w) := by
  intro n
  cases n with
  | zero => exact (by decide : 0<18)
  | succ n =>
    rw [layout]
    split
    · exact (by decide : 0<29)
    exact (by decide : 0<23)

theorem even (w : Tape) (i : Nat) : layout w (2*i+1)=plate (w i) := by
  rw [layout,if_pos (by omega),show 2*i/2=i by omega]
theorem odd (w : Tape) (i : Nat) : layout w (2*i+2)=meter := by
  rw [layout,if_neg (by omega)]

variable {z : Row} {j : Int} {i : Nat} {c : Bool} {w : Tape} {q : State}

theorem Active.begin (h : Active z j w i q) :
    z (j-5)=w i ∧ Mid (frame z 18) (j-29) w i q (w i) := by
  have a := h.2.ready (positive w) 1
  rw [parts,even] at a
  obtain ⟨x,y,_⟩ := issue h.1 a
  refine ⟨x,y,?_⟩
  have e : StripPlan.Clear z j (layout w (2*i+1)) := by
    rw [even]
    intro k r
    change k+29<36 at r
    exact h.1.clear k (by omega)
  have b := h.2.next (positive w) e
  rw [even] at b
  exact b

theorem Active.force (h : Active z j w i q) (d : Bool) :
    Mid (frame (revised z j d) 18) (j-29) w i q d := by
  have a := h.2.ready (positive w) 1
  rw [parts,even] at a
  have p : Strip z (j-29) 29 (plate (w i)).code := a.first
  refine ⟨step (preserved h.1 d) (installed p d),?_⟩
  intro k
  rw [same h.1 p d _ (by omega)]
  exact h.begin.2.2 k

theorem Mid.next (h : Mid z j w i q c) :
    Total (frame z 15) (j-23) q c ∧ Active (frame z 15) (j-23) w (i+1) (add q c) := by
  have a := h.2.ready (positive w) 1
  rw [parts,odd] at a
  have b := (read h.1 a).1
  refine ⟨b,b.port,?_⟩
  have e : StripPlan.Clear z j (layout w (2*i+2)) := by
    rw [odd]
    intro k r
    change k+23<30 at r
    exact h.1.port.clear k (by omega)
  have f := h.2.next (positive w) e
  rw [odd,show 2*i+2+1=2*(i+1)+1 by omega] at f
  exact f

theorem Mid.force {b : Bool} (h : Mid z j w i (small b) b) (d : Bool) :
    Mid (hidden z j d) j w i (small d) d := by
  refine ⟨patch h.1 d,?_⟩
  intro k
  rw [hidden,HiddenTile.Cascade.set,if_neg (by omega),h.2]

theorem Active.next (h : Active z j w i q) :
    Total (frame z 33) (j-52) q (w i) ∧
    Active (frame z 33) (j-52) w (i+1) (add q (w i)) := by
  rw [show (33:Nat)=18+15 by decide,Ruler.add,show j-52=j-29-23 by omega]
  exact h.begin.2.next

theorem Active.run (h : Active z j w i q) : Orbit z j w i q := by
  intro n
  induction n with
  | zero =>
    rw [amount,Nat.add_zero,Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.sub_zero]
    exact h
  | succ n ih =>
    rw [amount,←Nat.add_assoc,show 33*(n+1)=33*n+33 by omega,Ruler.add,
      show j-↑(52*(n+1):Nat)=j-↑(52*n:Nat)-52 by omega]
    exact ih.next.2

theorem Mid.branch {b : Bool} (h : Mid z j w i (small b) b) (d : Bool) :
    Port z j 3 ∧ z (j+13)=b ∧ Port (hidden z j d) j 3 ∧ hidden z j d (j+13)=d ∧
    (∀k,k≠j+13 → hidden z j d k=z k) ∧
    (crossing (frame (hidden z j d) 15) (j-23)=true ↔ d=true) ∧
    Orbit (frame (hidden z j d) 15) (j-23) w (i+1) (state d false) := by
  have v := h.force d
  obtain ⟨r,t⟩ := v.next
  rw [(twins b d).2.2.2] at t
  exact ⟨(equalPort h.1).1,(equalPort h.1).2,(equalPort v.1).1,(equalPort v.1).2,
    fun k f => by rw [hidden,HiddenTile.Cascade.set,if_neg f],
    r.test.trans (by cases d <;> decide),t.run⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Third

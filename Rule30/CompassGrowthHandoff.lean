import Rule30.CompassGrowthGate

/-!
Each reversal closes with a literal direction write. At the next
entry the very same ray holds the written bit, which decides whether
the incoming scan stops. The outward turn returns to the old tap.
The homeward turn uses the newly reached tap one level deeper.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open Ruler (frame add)
open Pulse (Path)
open HeadContact (Stops stops_iff)

def replace (x : Row) (r : Int) (b : Bool) : Row := fun i => if i=r then b else x i

namespace Deck
variable (d : Deck)

def distance (j : Nat) := (d.tip d.start-d.tap j).toNat
def stops (v : Row) (j : Nat) := Stops v (d.tip d.start) (d.distance j)

theorem test {x : Row} {j : Nat} (p : Path x (d.tap j) (d.tip d.start) true) :
    d.stops x j ↔ x (d.tap j)=true := by
  have e := p.order
  have v : d.tip d.start-↑(d.distance j)=d.tap j := by unfold distance;omega
  rw [stops,stops_iff p.first (by unfold distance;omega),v]
  exact and_iff_right (fun i l h => p.gap i (by omega) h)

theorem returned {p : Point} (h : d.Valid p) (z : p.age=d.finish p.control) :
    let r := d.tap p.control
    let y := frame (d.row p) 1
    let q := d.next p
    y r=(!p.out) ∧ q.j=p.control ∧ q.out=(!p.out) ∧ q.age=d.start ∧
      d.row q r=y r ∧ d.Gate q p.control (!p.out) := by
  have position : (d.next p).j=p.control ∧ (d.next p).out=(!p.out) ∧
      (d.next p).age=d.start := by
    rw [next,if_pos z,change]
    cases e : p.out <;> simp [entry,Point.control,e]
  obtain ⟨a,b,c⟩ := position
  have f := d.closing h
  have w : frame (d.row p) 1 (d.tap p.control)=(!p.out) := by
    rw [f.write,f.zero,f.bit,decide_eq_true z,Bool.xor_true]
  have g := d.sender (d.fresh h) (by rw [c];exact (d.bounds _).2.1)
  rw [a,b] at g
  exact ⟨w,a,b,c,g.bit.trans w.symm,g⟩

/-- This also holds for either replacement of the written bit and
arbitrary lower data. Nothing is done to the ordinary evolution. -/
theorem transmit {p : Point} (h : d.Valid p) (z : p.age=d.finish p.control)
    (v : Row) (same : ∀ i>d.tap p.control, v i=frame (d.row p) 1 i) :
    let r := d.tap p.control
    let y := frame v (d.cost p-1)
    y r=v r ∧ (∀ i>r, y i=d.row (d.next p) i) ∧
      (d.stops y p.control ↔ v r=true) ∧
      (0<d.total p.control → frame y 1 (r-1)=(y (r-1) ^^ v r)) := by
  let r := d.tap p.control
  let y := frame v (d.cost p-1)
  obtain ⟨_,_,_,a,b,g⟩ := d.returned h z
  have t : frame (frame (d.row p) 1) (d.cost p-1)=d.row (d.next p) := by
    have := (d.clock h).1
    rw [←add,show 1+(d.cost p-1)=d.cost p by omega,d.step h]
  obtain ⟨u,k⟩ := Path.reuse (t ▸ b : frame (frame (d.row p) 1) (d.cost p-1) r=
      frame (d.row p) 1 r) same
  rw [t] at k
  have f := g.path
  rw [a] at f
  have o := f.order
  have path : Path y r (d.tip d.start) true :=
    ⟨o,(k _ o).trans f.first,(k _ (by omega)).trans f.second,
      fun i l w => (k _ l).trans (f.gap _ l w)⟩
  refine ⟨u,k,(d.test path).trans (by change frame v (d.cost p-1) r=true ↔ v r=true;rw [u]),?_⟩
  intro pos
  have side := g.side (by rw [a,d.fixed];omega)
  unfold r at u k
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,
    show d.tap p.control-1+2=d.tap p.control+1 by omega,k (d.tap p.control+1) (by omega),side,u,Bool.or_false]

/-- Flipping one completed write reverses the next stop decision
and, on a nonempty leg, the choice to complement the adjacent bit. -/
theorem edited {p : Point} (h : d.Valid p) (z : p.age=d.finish p.control) :
    let r := d.tap p.control
    let x := d.row (d.next p)
    let w := frame (d.row p) 1
    let y := frame (replace w r p.out) (d.cost p-1)
    w r=(!p.out) ∧ x r=w r ∧ y r=p.out ∧
      (d.stops x p.control ↔ p.out=false) ∧ (d.stops y p.control ↔ p.out=true) ∧
      (0<d.total p.control →
        frame x 1 (r-1)=(x (r-1) ^^ !p.out) ∧ frame y 1 (r-1)=(y (r-1) ^^ p.out)) := by
  let r := d.tap p.control
  let w := frame (d.row p) 1
  obtain ⟨f,_,_,a,b,g⟩ := d.returned h z
  obtain ⟨u,_,v,t⟩ := d.transmit h z (replace w r p.out)
    (by intro i hi;rw [replace,if_neg (show i≠r by unfold r;omega)])
  have q : replace w r p.out (d.tap p.control)=p.out := by simp [replace,r]
  rw [q] at u v t
  have path := g.path
  rw [a] at path
  refine ⟨f,b,u,?_,v,fun pos => ⟨d.side_write g (by rw [a,d.fixed];omega),t pos⟩⟩
  rw [d.test path,b,f,Bool.not_eq_true']

/-- On an ordinary reverse launch the pulse passes the two active
taps and stops exactly at the following one. -/
theorem deeper_stop (j : Nat) : d.stops (d.row (d.entry j false)) (j+2) := by
  have g := d.gate (d.entry j false) (j+2) 0 (d.bounds j).1 (d.bounds _).2.1
    (by change 4*d.period j=d.period (j+1+1)*(0+1);rw [d.double,d.double];omega)
  exact (d.test g.path).mpr g.bit

end Deck
end Rule30.Rotor.Front.Pair.Compass.Growth

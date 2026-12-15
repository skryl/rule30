import Rule30.CompassGrowthCounterSealDirect

/-!
One reader recovers every post-write visit on the very row feeding
the stationary detector. The same reader also witnesses an alternative
control choice after a single intervention at the final gate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Guard (stamp)
open Clock (Crop)
open Ruler (frame)

theorem contact (s : Crop) :
    (scan s).result=s.data (↑(Clock.right s)+(scan s).site) := by
  let w := span (Clock.right s)-2
  let n := (header 0 w).label
  let k := Odometer.first n.testBit (n.log2+1)
  let p := Two.Ray.ROM.decode n.testBit k
  change (query p w (trace s)).result=s.data (↑(Clock.right s)+(query p w (trace s)).site)
  rfl

structure Segment (b y : Board) : Prop where
  start : y.start=b.start
  delay : b.delay≤y.delay
  depth : b.depth≤y.depth
  upper : ∀ i≥-↑b.depth,y.x i=b.x i

theorem Segment.refl (b : Board) : Segment b b :=
  ⟨rfl,Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩

theorem Segment.trans {b y z : Board} (h : Segment b y) (g : Segment y z) :
    Segment b z := by
  refine ⟨g.start.trans h.start,Nat.le_trans h.delay g.delay,Nat.le_trans h.depth g.depth,?_⟩
  intro i hi
  rw [g.upper _ (by have := h.depth;omega),h.upper _ hi]

def tap (b y : Board) := (↑(y.pos b.delay):Int)-↑b.depth

namespace Mounted
variable {k : Nat} {p : Program k} {c : State k} {i : Nat} {b : Board} (h : Mounted p c i b)
include h

theorem size {j : Nat} {s : Crop} (g : span (Clock.right s)=2*(b.start+stamp p c j)) :
    span (Clock.right s)-2=(Compare.visited p c j).width := by
  have e := Compare.length p c j
  rw [g,h.start]
  unfold Compare.absolute at e
  unfold Compare.visited
  omega

theorem visit {j : Nat} (l : j≤i) {s : Crop} {y : Board} (r : Segment b y)
    (a : s.data=run y.seed (stamp p c j)) (g : y.pos (stamp p c j)≤s.radius) :
    let v := scan s
    v.before=⟨k,p,source p c j⟩ ∧ v.after=⟨k,p,source p c (j+1)⟩ ∧
      v.result=expected p (source p c j) ∧ v.result=s.data (↑(Clock.right s)+v.site) ∧
      stamp p c j+1+v.rest=stamp p c (j+1) := by
  obtain ⟨t,u⟩ := h.interval l
  obtain ⟨f,w⟩ := y.observed a g (Nat.le_trans t r.delay)
  rw [r.start] at f
  have d : ∀ n≥-↑b.depth,trace s n=frame b.x (stamp p c j) n := by
    intro n hn
    rw [w _ (by have := r.depth;omega)]
    exact Ruler.same r.upper _ n hn
  rw [h.row,physical] at d
  have z := selected (z:=trace s) (Guard.stage p c j)
    (fun r hr => d r (Int.le_trans u hr))
  dsimp only
  refine ⟨?_,?_,?_,contact s,?_⟩
  · rw [scan,h.size f];exact z.1
  · rw [scan,h.size f,source,Stop.successor];exact z.2.1
  · rw [scan,h.size f];exact z.2.2.2.1
  rw [scan,h.size f,stamp,stamp,Nat.add_assoc,show
    1+(parse (Compare.visited p c j).width (trace s)).rest=cost (state (initial p c) j)
    from z.2.2.2.2]
  have e := ((installed p c).schedule j).2
  omega

omit h in
theorem target (b : Board) : ↑(b.pos b.delay)=b.target+↑b.depth := by
  rw [b.position,Board.offset,Int.sub_add_cancel]
  rfl

theorem installed {s : Crop} {y : Board} (m : Segment b y) (v : Bool)
    (a : s.data=replace (run y.seed b.delay) (tap b y) v) (l : y.pos b.delay≤s.radius) :
    Clock.right s=y.pos b.delay ∧ trace s (-↑b.depth)=v ∧
      ∀ r> -↑b.depth,trace s r=frame (Compare.visited p c i).data 1 r := by
  have g : tap b y<(↑(y.pos b.delay):Int) := by unfold tap;have := h.positive;omega
  have e : Clock.right s=y.pos b.delay := by
    apply measured_right _ l
    obtain ⟨u,f⟩ := y.last b.delay
    rw [a]
    constructor
    · rw [replace,if_neg (by omega)];exact u
    intro r hr
    rw [replace,if_neg (by omega)]
    exact f r hr
  refine ⟨e,?_,?_⟩
  · rw [trace,e,PhaseReader.atSite,a,replace,if_pos (by unfold tap;omega)]
  intro r hr
  rw [trace,e,PhaseReader.atSite,a,replace,if_neg (by unfold tap;omega),y.position]
  have f := (y.preserved b.delay r (by have := m.depth;omega)).trans
    (Ruler.same m.upper b.delay r (Int.le_of_lt hr))
  rw [h.row,h.delay,physical] at f
  rw [h.delay]
  exact f

theorem alternate {s : Crop} {y : Board} (g : Segment b y) (v : Bool)
    (a : s.data=replace (run y.seed b.delay) (tap b y) v) (l : y.pos b.delay≤s.radius) :
    let q := scan s
    q.before=⟨k,p,source p c i⟩ ∧ q.after=⟨k,p,update p (source p c i) v⟩ ∧
      q.result=v ∧ ↑(Clock.right s)+q.site=tap b y := by
  obtain ⟨e,d,f⟩ := h.installed g v a l
  have m : span (Clock.right s)=2*(b.start+stamp p c i) := by
    rw [e,y.extent g.delay,g.start,h.delay]
  have r : output (program p) (Compare.visited p c i)= -↑b.depth := by
    rw [wire p c i h.test,h.depth]
  have j : ((Compare.visited p c i).field (limit k)).ray= -↑b.depth := by rw [ray,h.depth]
  have z := Seal.reading (Compare.live p c i) (z:=trace s) (by
    intro u hu ne
    rw [r] at ne
    rw [j] at hu
    exact f _ (by omega))
  dsimp only at z ⊢
  rw [r,d] at z
  rw [scan,h.size m,z]
  refine ⟨rfl,rfl,rfl,?_⟩
  change ↑(Clock.right s)+ -↑b.depth=tap b y
  rw [e,tap]
  omega

end Mounted
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal

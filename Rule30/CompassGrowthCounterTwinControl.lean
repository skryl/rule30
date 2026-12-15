import Rule30.CompassGrowthCounterTwinRead

/-!
On the common clock, an intervention at the final X decision
preserves the reconstructed width and all earlier evidence. It
controls the new PC, second wire and eventual fixed detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Race (machine stage mark beginAt)
open Clock (Crop)

variable (x y : Nat)

theorem edge :
    (↑((launch x y).pos (stage x y).delay):Int)=(launch x y).target+1+↑(stage x y).depth := by
  have a := (entry x y).sourceSite false
  change (↑((launch x y).pos (stage x y).delay):Int)-↑(stage x y).depth=
    (launch x y).target+1 at a
  omega

theorem response :
    let b := launch x y
    let z := run b.seed (stage x y).delay
    z (b.target-1)=false ∧ z b.target=false ∧ z (b.target+1)=decide (x≤y) ∧
      run z 1 b.target=decide (x≤y) := by
  have e := (entry x y).socket false
  have g : (entry x y).result=decide (x≤y) := by
    have a := decision x y
    rw [launch,Board.linked,Bool.false_or] at a
    exact a
  rw [g] at e
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  rw [←run_add]
  change run (launch x y).seed (launch x y).delay (launch x y).target=_
  rw [(launch x y).restored.1,(launch x y).received]
  exact decision x y

variable {s : Crop} (v : Bool)
  (a : s.data=replace (run (launch x y).seed (stage x y).delay) ((launch x y).target+1) v)
  (g : (launch x y).pos (stage x y).delay≤s.radius)
include a g

theorem unchanged :
    let b := stage x y
    Clock.right s=(launch x y).pos b.delay ∧ age s=b.start+b.delay ∧
      trace s (-↑b.depth)=v ∧
      ∀ r> -(↑b.depth:Int),trace s r=Fast.origin (b.start+b.delay) r := by
  let y0 := launch x y
  let t := (stage x y).delay
  let d := (stage x y).depth
  have eq : (↑(y0.pos t):Int)=y0.target+1+↑d := edge x y
  have l : 0<d := (Race.proper x y).positive
  have f : Clock.right s=y0.pos t := by
    apply measured_right _ g
    obtain ⟨u,m⟩ := y0.last t
    rw [a]
    change Last (replace (run y0.seed t) (y0.target+1) v) (y0.pos t)
    constructor
    · rw [replace,if_neg (by omega)];exact u
    intro r hr
    rw [replace,if_neg (by omega)];exact m r hr
  have h : ∀ r> -(d:Int),trace s r=Fast.origin ((stage x y).start+t) r := by
    intro r hr
    have n := observed x y (s:=⟨run y0.seed t,s.radius⟩) (t:=t) rfl g r (Int.le_of_lt hr)
    have m : Clock.right ⟨run y0.seed t,s.radius⟩=y0.pos t :=
      measured_right (y0.last t) g
    rw [trace,m,PhaseReader.atSite] at n
    rw [trace,f,PhaseReader.atSite,a,replace,if_neg (by change ↑(y0.pos t)+r≠y0.target+1;omega)]
    exact n
  refine ⟨f,measured x y (Nat.le_succ _) f h,?_,h⟩
  rw [trace,f,PhaseReader.atSite,a,replace,if_pos (by change ↑(y0.pos t)+ -↑d=y0.target+1;omega)]

theorem branch :
    let q := scan s
    q.before=⟨2,machine,Race.row (x-y) (y-x)⟩ ∧
      q.after=⟨2,machine,update machine (Race.row (x-y) (y-x)) v⟩ ∧
      q.result=v ∧ ↑(Clock.right s)+q.site=(launch x y).target+1 ∧
      run s.data 1 (launch x y).target=v ∧ (Stop.detector.eventually s.data ↔ v=false) := by
  let c := beginAt x y
  let b := stage x y
  let i := mark x y
  obtain ⟨e,w,d,f⟩ := unchanged x y v a g
  have m : 2*age s-2=(Compare.visited machine c i).width := by
    have j : (Compare.visited machine c i).width+2=2*(b.start+Guard.stamp machine c i) :=
      Compare.length machine c i
    rw [show age s=b.start+b.delay from w,show b.delay=Guard.stamp machine c i from
      (Race.proper x y).delay]
    omega
  have t : Fast.origin (b.start+b.delay)=Ruler.frame (Compare.visited machine c i).data 1 := by
    rw [show b.delay=Guard.stamp machine c i from (Race.proper x y).delay,Fast.origin,Ruler.add]
    have g0 : Ruler.frame Rule30.Counter.one b.start=(initial machine c).data :=
      (Guard.regular machine c).synced.2.symm
    rw [g0]
    exact physical _ _ _
  have k : output (program machine) (Compare.visited machine c i)= -(b.depth:Int) := by
    rw [wire machine c i (Race.proper x y).test,
      show b.depth=Compare.extent machine c i from (Race.proper x y).depth]
  have j : ((Compare.visited machine c i).field (limit 2)).ray= -(b.depth:Int) := by
    rw [Seal.ray,show b.depth=Compare.extent machine c i from (Race.proper x y).depth]
  have z := Seal.reading (Compare.live machine c i) (z:=trace s) (by
    intro u hu ne
    rw [k] at ne
    rw [j] at hu
    rw [←t]
    exact f _ (show -(b.depth:Int)<u by omega))
  dsimp only at z ⊢
  rw [k,show trace s (-↑b.depth)=v from d,
    show Compare.current machine c i=Race.row (x-y) (y-x) from Race.final x y] at z
  rw [scan,m,z]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · change ↑(Clock.right s)+ -(↑(stage x y).depth:Int)=(launch x y).target+1
    rw [e,edge]
    omega
  rw [a]
  exact (entry x y).intervention v

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin

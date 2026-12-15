import Rule30.CompassGrowthCounterTwinTime

/-!
A common post-write reader for both orders. A single additional
comparison restores the original width. The distinguishing input
cell is strictly above the decision itself.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
open Race (machine beginAt stage mark)
open Clock (Crop)

def sample (t d : Nat) :=
  Fast.origin (t%Compare.period (valuation d)) (ray d)

theorem reduced (t d : Nat) : sample t d=Fast.origin t (ray d) := by
  let j := valuation d
  have h := Compare.repeated j (t%Compare.period j) (t/Compare.period j)
    (Int.le_refl (-↑(Guard.depth j)))
  rw [Nat.mod_add_div] at h
  exact h.symm

def age (s : Crop) :=
  let p := unpack (Clock.right s)
  let x := p.1
  let y := p.2.1
  let t := p.2.2
  let a := (stage x y).start+t
  if trace s (ray (x-y))=sample a (x-y) then a else a+(x-y)

def scan (s : Crop) := parse (2*age s-2) (trace s)

variable (x y : Nat)

theorem high : -(↑(stage x y).depth:Int)<ray (max x y-min x y) := by
  rw [(Race.proper x y).depth]
  exact above x y

theorem measured {s : Crop} {t : Nat} (l : t≤(launch x y).delay)
    (e : Clock.right s=(launch x y).pos t)
    (a : ∀ i> -(↑(stage x y).depth:Int),trace s i=Fast.origin ((stage x y).start+t) i) :
    age s=(stage x y).start+t := by
  have u := a _ (high x y)
  rw [age,e,summary x y l]
  dsimp only
  rw [u,reduced]
  by_cases h : y≤x
  · rw [Nat.max_eq_left h,Nat.min_eq_right h,if_pos rfl]
  have f := difference y x (by omega)
  have g : (stage x y).start+t=(stage y x).start+t+(y-x) := by omega
  rw [Nat.max_eq_right (by omega : x≤y),Nat.min_eq_left (by omega : x≤y),g,
    if_neg (disagrees _ _ (by omega : 0<y-x))]

theorem clock {s : Crop} {t : Nat} (l : t≤(launch x y).delay)
    (a : s.data=run (launch x y).seed t) (g : (launch x y).pos t≤s.radius) :
    age s=(stage x y).start+t := by
  have e : Clock.right s=(launch x y).pos t :=
    measured_right (by rw [a];exact (launch x y).last t) g
  exact measured x y l e (fun i hi => observed x y a g _ (Int.le_of_lt hi))

theorem restored {s : Crop} {t : Nat} (l : t≤(launch x y).delay)
    (a : s.data=run (launch x y).seed t) (g : (launch x y).pos t≤s.radius) :
    scan s=parse (2*((stage x y).start+t)-2) (trace s) := by
  rw [scan,clock x y l a g]

theorem visits {j : Nat} (l : j≤mark x y) {s : Crop}
    (a : s.data=run (code.row (Growth.input x y)) (Guard.stamp machine (beginAt x y) j))
    (g : (launch x y).pos (Guard.stamp machine (beginAt x y) j)≤s.radius) :
    let u := scan s
    u.before=⟨2,machine,Race.atStep x y j⟩ ∧ u.after=⟨2,machine,Race.atStep x y (j+1)⟩ ∧
      u.result=expected machine (Race.atStep x y j) ∧
      u.result=s.data (↑(Clock.right s)+u.site) ∧
      Guard.stamp machine (beginAt x y) j+1+u.rest=Guard.stamp machine (beginAt x y) (j+1) := by
  let c := beginAt x y
  let t := Guard.stamp machine c j
  let b := stage x y
  rw [prepared_row] at a
  obtain ⟨w,r⟩ := (Race.proper x y).interval l
  have d : t≤(launch x y).delay := Nat.le_trans w (Nat.le_succ _)
  have m : 2*(b.start+t)-2=(Compare.visited machine c j).width := by
    have e : (Compare.visited machine c j).width+2=2*(b.start+t) :=
      Compare.length machine c j
    omega
  have f := observed x y a g
  have e : Fast.origin (b.start+t)=Ruler.frame (Compare.visited machine c j).data 1 := by
    rw [Fast.origin,Ruler.add]
    have h : Ruler.frame Rule30.Counter.one b.start=(initial machine c).data :=
      (Guard.regular machine c).synced.2.symm
    rw [h]
    exact physical _ _ _
  change ∀ i≥-↑b.depth,trace s i=Fast.origin (b.start+t) i at f
  rw [e] at f
  have z := selected (z:=trace s) (Guard.stage machine c j)
    (fun i hi => f i (Int.le_trans r hi))
  dsimp only
  have u : scan s=parse (Compare.visited machine c j).width (trace s) := by
    rw [restored x y d a g,←m]
  rw [u]
  refine ⟨z.1,?_,z.2.2.2.1,?_,?_⟩
  · rw [Race.successor];exact z.2.1
  · rfl
  have o := ((installed machine c).schedule j).2
  have p : 1+(parse (Compare.visited machine c j).width (trace s)).rest=
      cost (state (initial machine c) j) := z.2.2.2.2
  change Guard.stamp machine c j+1+_=Guard.stamp machine c (j+1)
  unfold Guard.stamp
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin

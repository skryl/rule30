import Rule30.CompassGrowth

/-!
The sender falls by one, and the receiver rises by one. During
growth the return sender is empty and only X increases. Growth can
have length zero. A reversal preserves both complete balances.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Deck
open Ruler (frame add)

variable (d : Deck)

def report (p : Point) := (p.j,p.out,d.x p,d.y p)

def command (j : Nat) (out : Bool) (x y : Nat) : Nat × Bool × Nat × Nat :=
  if out then
    if x=0 then (j,false,x,y) else (j,true,x-1,y+1)
  else if y>0 then (j,false,x+1,y-1)
  else if x<d.total (j+1) then (j,false,x+1,y)
  else (j+1,true,x,y)

theorem fixed (j : Nat) : d.finish j=d.start+d.total j := by
  have := d.fits j
  unfold finish start total
  omega

theorem nondecreasing (j : Nat) : d.total j≤d.total (j+1) :=
  Nat.sub_le_sub_right (d.longer _) _

theorem load (j : Nat) :
    d.report (d.entry j true)=(j,true,d.total j,0) ∧
    d.report (d.entry j false)=(j,false,0,d.total j) := by
  simp [report,entry,x,y,d.fixed];omega

theorem command_step {p : Point} (h : d.Valid p) :
    d.report (d.next p)=d.command p.j p.out (d.x p) (d.y p) := by
  have a := d.nondecreasing p.j
  unfold Valid Point.control at h
  cases o : p.out
  · simp [o,d.fixed] at h
    by_cases endLeg : p.age=d.finish (p.j+1)
    · rw [next,if_pos (by simpa [Point.control,o]),change,if_neg (by simp [o]),(d.load _).1]
      rw [d.fixed] at endLeg
      simp [command,x,y,o,d.fixed]
      split <;> (try split) <;> simp <;> omega
    rw [next,if_neg (by simpa [Point.control,o])]
    rw [d.fixed] at endLeg
    simp [report,command,x,y,o,d.fixed]
    split <;> (try split) <;> simp <;> omega
  · simp [o,d.fixed] at h
    by_cases endLeg : p.age=d.finish p.j
    · rw [next,if_pos (by simpa [Point.control,o]),change,if_pos o,(d.load _).2]
      rw [d.fixed] at endLeg
      simp [command,x,y,o,d.fixed,endLeg];omega
    rw [next,if_neg (by simpa [Point.control,o])]
    rw [d.fixed] at endLeg
    simp [report,command,x,y,o,d.fixed]
    split <;> (try split) <;> simp <;> omega

theorem unit {p : Point} (u : p.age<d.finish p.control) :
    d.cost p=1 ∧ d.next p={p with age:=p.age+1} := by
  rw [cost,next,if_neg (Nat.ne_of_lt u)]
  simp [time,Nat.add_assoc];omega

def elapsed (p : Point) : Nat → Nat
  | 0 => 0
  | n+1 => d.cost p + elapsed (d.next p) n

theorem trajectory {p : Point} (h : d.Valid p) (n : Nat) :
    let q := iterateSource d.next p n
    n≤d.elapsed p n ∧ d.Valid q ∧
      d.time p+d.elapsed p n=d.time q ∧
      frame (d.row p) (d.elapsed p n)=d.row q := by
  induction n generalizing p with
  | zero => exact ⟨Nat.zero_le _,h,rfl,Ruler.origin _⟩
  | succ n ih =>
    simp only [iterateSource,elapsed,add,d.step h]
    obtain ⟨a,b,c,e⟩ := ih (d.fresh h)
    obtain ⟨f,g⟩ := d.clock h
    exact ⟨by omega,b,by omega,e⟩

theorem combine (p : Point) (n m : Nat) :
    iterateSource d.next p (n+m)=iterateSource d.next (iterateSource d.next p n) m := by
  induction n generalizing p with
  | zero => simp [iterateSource]
  | succ n ih => simp only [Nat.succ_add,iterateSource,ih]

/-- Every remaining test up through the final decision is seen. -/
theorem slide {p : Point} (n : Nat) (e : p.age+n≤d.finish p.control) :
    iterateSource d.next p n={p with age:=p.age+n} := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,(d.unit (show p.age<d.finish p.control by omega)).2]
    rw [ih (by change p.age+1+n≤d.finish p.control;omega)]
    simp only [show p.age+1+n=p.age+(n+1) by omega]

theorem turn {p : Point} (h : d.Valid p) :
    ∃ n, iterateSource d.next p n=d.change p := by
  let m := d.finish p.control-p.age
  have u : p.age+m=d.finish p.control := Nat.add_sub_of_le h.2
  refine ⟨m+1,?_⟩
  rw [d.combine,d.slide _ (Nat.le_of_eq u),u,iterateSource,iterateSource]
  exact if_pos rfl

theorem next_level {p : Point} (h : d.Valid p) :
    ∃ n, iterateSource d.next p n=d.entry (p.j+1) true := by
  obtain ⟨n,v⟩ := d.turn h
  rw [change] at v
  split at v
  · obtain ⟨m,e⟩ := d.turn (d.first p.j false)
    exact ⟨n+m,by rw [d.combine,v,e];rfl⟩
  exact ⟨n,v⟩

theorem levels {p : Point} (h : d.Valid p) (k : Nat) :
    ∃ n, iterateSource d.next p n=d.entry (p.j+k+1) true := by
  induction k with
  | zero => exact d.next_level h
  | succ k ih =>
    obtain ⟨n,e⟩ := ih
    obtain ⟨m,f⟩ := d.next_level (d.first (p.j+k+1) true)
    refine ⟨n+m,?_⟩
    rw [d.combine,e,f]
    rfl

/-- Both directions occur on one run at arbitrarily large totals. -/
theorem unbounded {p : Point} (h : d.Valid p) (bound : Nat) :
    ∃ j n m, bound<d.total j ∧
      d.report (iterateSource d.next p n)=(j,true,d.total j,0) ∧
      d.report (iterateSource d.next p (n+m))=(j,false,0,d.total j) := by
  let k := 2*bound+2*d.pad+4
  let j := p.j+k+1
  obtain ⟨n,a⟩ := d.levels h k
  obtain ⟨m,b⟩ := d.turn (d.first j true)
  have g := d.reach j
  refine ⟨j,n,m,by unfold j k at *;omega,?_,?_⟩
  · rw [a];exact (d.load j).1
  rw [d.combine,a]
  change d.report (iterateSource d.next (d.entry j true) m)=_
  rw [b];exact (d.load j).2

end Rule30.Rotor.Front.Pair.Compass.Growth.Deck

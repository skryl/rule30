import Rule30.CompassGrowthCounterBeaconInput

/-!
The first light at the origin measures the complete unary operand.
For DECJZ the event at the earlier deadline reads the actual gate
written one tick after launch. Replacing that physical gate alone
replaces the bit received at the deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon
open Fast.Timer (detector fires cone)

variable {k : Nat} (p : Program k) (c : State k) (t : Nat)

theorem first_light :
    let x := code.row (input p c t)
    let h := first p c t
    (∀ i<h, ¬detector.fires (run x i)) ∧ detector.fires (run x h) := by
  let h := first p c t
  obtain ⟨e,r⟩ := raw p c t
  have a := (cone r h (Nat.le_refl _)).1
  rw [Int.sub_self,e] at a
  refine ⟨?_,(fires _).mpr a⟩
  intro i l
  rw [fires,(cone r i (by omega)).2 _ (by omega) (by omega)]
  decide

theorem deadline :
    let x := code.row (input p c t)
    (∀ i<t+1, ¬detector.fires (run x i)) ∧
      (detector.fires (run x (t+1)) ↔ amount p c=0) := by
  obtain ⟨d,e⟩ := first_light p c t
  unfold first at d e
  refine ⟨fun i l => d i (by omega),?_⟩
  by_cases z : amount p c=0
  · simp only [z,Nat.mul_zero,Nat.add_zero] at e
    exact ⟨fun _ => z,fun _ => e⟩
  exact ⟨fun h => False.elim (d _ (by omega) h),fun h => False.elim (z h)⟩

theorem clear :
    let x := code.row (input p c t)
    ∀ i, -(t:Int)≤i → i<(t:Int) → run x 1 i=false := by
  have g := (raw p c t).2
  have f : t+1≤first p c t := by unfold first;omega
  exact fun i l e => (cone g 1 (by omega)).2 i (by omega) (by omega)

def edited (b : Bool) := replace (run (code.row (input p c t)) 1) t b

theorem forced (b : Bool) :
    let y := edited p c t b
    (∀ i<t, ¬detector.fires (run y i)) ∧ run y t 0=b ∧
      (detector.fires (run y t) ↔ b=true) := by
  let y := edited p c t b
  have d : y t=b := by simp [y,edited,replace]
  have r : ∀ i, -(t:Int)≤i → i<(t:Int) → y i=false := by
    intro i l e
    rw [show y=edited p c t b from rfl,edited,replace,if_neg (by omega)]
    exact clear p c t i l e
  have a := (cone r t (Nat.le_refl _)).1
  rw [Int.sub_self,d] at a
  refine ⟨?_,a,by rw [fires,a]⟩
  intro i l
  rw [fires,(cone r i (by omega)).2 _ (by omega) (by omega)]
  decide

theorem address (d : branch (p c.pc)=true) :
    port (post (row p c t))+↑(offset p c t+1:Nat)=↑t := by
  let q := program p
  let s := save p c
  let u := row p c t
  have g := live p c t
  have h : branch (q s.pc)=true := by
    rw [show q s.pc=convert p (p c.pc) from fetched p c]
    cases a : p c.pc <;> simp [branch,convert] at * <;> simp [a,branch] at d
  have l := Holds.recovered g (Table.signal q u)
  rw [unchanged] at l
  have f := Table.Beacon.fits q s t
  have e := (Table.Beacon.fields q s t).2
  rw [port,g.access,l.2.1]
  change output q (Table.Beacon.row q s t)+↑(Table.Beacon.origin s t+1:Nat)=_
  rw [f.port,if_pos h,e]
  have j := (Table.Beacon.location q s t).1
  change Table.Beacon.ray s t+↑(Table.Beacon.origin s t+1:Nat)=_
  omega

theorem gate (d : branch (p c.pc)=true) :
    let x := code.row (input p c t)
    let v := post (row p c t)
    run x 1 t=bit v ∧ bit v=decide (amount p c=0) ∧ run x (t+1) 0=bit v := by
  have a := address p c t d
  have b := (live p c t).observe.2.1
  rw [expected,if_pos d] at b
  refine ⟨?_,b,?_⟩
  · rw [prepare,Clock.shifted]
    change run (row p c t).data 1 ((t:Int)-↑(offset p c t))=
      run (row p c t).data 1 (port (post (row p c t))+↑(1:Nat))
    rw [show (t:Int)-↑(offset p c t)=port (post (row p c t))+↑(1:Nat) by omega]
  have f := (deadline p c t).2
  rw [fires] at f
  rw [b]
  exact Bool.eq_iff_iff.mpr (by simpa using f)

theorem reposition (d : branch (p c.pc)=true) (b : Bool) :
    edited p c t b=Clock.shift (write (post (row p c t)) b).data (offset p c t+1) := by
  have a := address p c t d
  rw [edited,prepare,Clock.shifted]
  funext i
  change replace (Clock.shift _ _) t b i=
    replace (Ruler.frame (row p c t).data 1) (port (post (row p c t))) b (i-↑(offset p c t+1:Nat))
  rw [replace,replace,Clock.shift,Ruler.frame,
    show i-↑(offset p c t+1:Nat)+↑(1:Nat)=i-↑(offset p c t) by omega]
  split <;> split <;> first | rfl | omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon

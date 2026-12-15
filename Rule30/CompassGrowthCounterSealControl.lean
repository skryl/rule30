import Rule30.CompassGrowthCounterSealRace

/-!
Both downstream choices on the same row. An edit at the first
wire changes the reconstructed register transition, the second
wire and the all-time detector. An independent edit one tick
later, leaving the entire first computation alone, also controls
the detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Guard (stamp)
open Clock (Crop)

theorem Board.covers (b : Board) (v : Bool) : Segment b (b.extend v) :=
  ⟨rfl,Nat.le_succ _,Nat.le_add_right _ _,b.untouched v⟩

theorem Board.sourceSite (b : Board) (v : Bool) :
    tap b (b.extend v)=(b.extend v).target+1 := by
  rw [tap,Board.position,Board.offset,Board.edge]
  change (b.extend v).target+↑(b.depth+2:Nat)-↑(b.delay+1:Nat)+↑b.delay-↑b.depth=_
  omega

namespace Race
variable (x y : Nat)

theorem built : code.row (Growth.input x y)=(launch x y).seed := encoded launch x y

theorem response :
    let b := launch x y
    let z := run b.seed (stage x y).delay
    z (b.target-1)=false ∧ z b.target=false ∧ z (b.target+1)=decide (x≤y) ∧
      run z 1 b.target=decide (x≤y) := by
  obtain ⟨a,d,f⟩ := (stage x y).socket false
  have l := f.trans (decided x y)
  refine ⟨a,d,l,?_⟩
  change localRule (run (launch x y).seed (stage x y).delay ((launch x y).target-1))
    (run (launch x y).seed (stage x y).delay (launch x y).target)
    (run (launch x y).seed (stage x y).delay ((launch x y).target+1))=_
  unfold launch
  rw [a,d,l]
  simp [localRule]

theorem decision : (launch x y).result=decide (x≤y) := by
  rw [launch,Board.linked,decided,Bool.false_or]

theorem event : Stop.detector.eventually (launch x y).seed ↔ y<x := by
  rw [(launch x y).exact]
  change (launch x y).result=false ↔ _
  rw [decision]
  simp

theorem first (a : y<x) :
    let b := launch x y
    Stop.detector.fires (run b.seed b.arrival) ∧
      ∀ t<b.arrival, ¬Stop.detector.fires (run b.seed t) :=
  (launch x y).signal ((decision x y).trans (decide_eq_false (by omega)))

theorem visits {j : Nat} (l : j≤mark x y) {s : Crop}
    (a : s.data=run (code.row (Growth.input x y)) (stamp machine (beginAt x y) j))
    (g : (launch x y).pos (stamp machine (beginAt x y) j)≤s.radius) :
    let v := scan s
    v.before=⟨2,machine,atStep x y j⟩ ∧ v.after=⟨2,machine,atStep x y (j+1)⟩ ∧
      v.result=expected machine (atStep x y j) ∧
      v.result=s.data (↑(Clock.right s)+v.site) ∧
      stamp machine (beginAt x y) j+1+v.rest=stamp machine (beginAt x y) (j+1) := by
  rw [built] at a
  exact (proper x y).visit l ((stage x y).covers false) a g

theorem branch (v : Bool) {s : Crop}
    (a : s.data=replace (run (launch x y).seed (stage x y).delay) ((launch x y).target+1) v)
    (g : (launch x y).pos (stage x y).delay≤s.radius) :
    let q := scan s
    q.before=⟨2,machine,row (x-y) (y-x)⟩ ∧
      q.after=⟨2,machine,update machine (row (x-y) (y-x)) v⟩ ∧
      q.result=v ∧ ↑(Clock.right s)+q.site=(launch x y).target+1 ∧
      run s.data 1 (launch x y).target=v ∧ (Stop.detector.eventually s.data ↔ v=false) := by
  have m := (stage x y).sourceSite false
  have r := (proper x y).alternate ((stage x y).covers false) v
    (s:=s) (by rw [m];exact a) g
  have f : source machine (beginAt x y) (mark x y)=row (x-y) (y-x) := final x y
  rw [f,m] at r
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2,by rw [a];exact (stage x y).intervention v⟩

theorem second (v : Bool) :
    Stop.detector.eventually (replace (run (launch x y).seed (launch x y).delay)
      (launch x y).target v) ↔ v=false := (launch x y).output v

/-- On the only reachable final Y test its active register is zero.
The second gate outputs its low-active zero flag. -/
theorem terminal (a : y<x) :
    let b := launch x y
    let q := atStep x y (mark x y+1)
    q.pc=1 ∧ q.y=0 ∧ run b.seed b.delay b.target=(!expected machine q) ∧
      Two.stopped machine (Two.step machine q) := by
  dsimp only
  rw [(exit x y a).1,(launch x y).restored.1,(launch x y).received]
  refine ⟨rfl,rfl,?_,rfl⟩
  exact (decision x y).trans (decide_eq_false (by omega))

end Race
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal

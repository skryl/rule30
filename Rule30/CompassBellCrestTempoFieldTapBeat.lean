import Rule30.CompassBellCrestTempoFieldBeat

/-! The same site-2 test on any addressed Queue launch, including
through edits of either generated pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (Clock)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field (Tap.hit)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def modified (x : Row) (d : Nat) (j : Int) (t : Nat) :=
  if t<d then run x t 2 else run (flip (run x d) j) (t-d) 2

theorem edited {x : Row} {t d u : Nat} {j : Int}
    (g : Key.Open (run x t) (Focus.station t) false)
    (h : d+u=t) (l : 2+↑u<j)
    (a : Key.Open (run (flip (run x d) j) u) (Focus.station t) false) :
    FieldBeat.clock (modified x d j) (FieldBeat.date t)
      (run (flip (run x d) j) u (Key.tap (Focus.station t)) == false) := by
  apply FieldBeat.full g a
  · intro i hi
    rw [modified]
    split
    · rfl
    have f : run (flip (run x d) j) (i-d) 2=run (run x d) (i-d) 2 := by
      apply light_cone
      intro w _ v
      rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg (by omega)]
    rw [f,←run_add,Nat.add_sub_of_le (by omega)]
  intro i
  rw [modified,if_neg (by omega),←run_add,show t+i-d=u+i by omega]

variable (c : Clock) (n j : Nat) (e : Bool)

def tapSignal :=
  Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.hit (Key.polarity c j) e
    (run (board c n j e) (c.P*n) (input (c.P*n)))

theorem rawClock :
    FieldBeat.clock (FieldBeat.column (board c n j e)) (FieldBeat.date (c.P*n+24))
      (tapSignal c n j e) := by
  have g := FieldBeat.ordinary (t:=c.P*n+24) (opening c n j e)
  have f := (launchAt c n j e).result.2
  rw [←run_add] at f
  change run _ _ (Key.tap (Focus.station (c.P*n+24)))=(!tapSignal c n j e) at f
  rw [f,show ∀u : Bool,((!u) == false)=u by decide] at g
  exact g

theorem primaryClock :
    let t := c.P*n
    let k := Key.tap (station t)
    FieldBeat.clock (modified (board c n j e) (t+7) (k+1)) (FieldBeat.date (t+24))
      (!tapSignal c n j e) := by
  let t := c.P*n
  let k := Key.tap (station t)
  let x := board c n j e
  have a := launchAt c n j e
  have q : Key.Open (run (flip (run x (t+7)) (k+1)) 17) (station t) false ∧
      run (flip (run x (t+7)) (k+1)) 17 k=tapSignal c n j e := by
    rw [run_add x t 7,show 17=1+16 by rfl,run_add,
      show run (flip (run (run x t) 7) (k+1)) 1=flip (run (run x t) 8) (k+2)
        from a.second.2.2.1]
    simpa using a.launch.2.switchControl.result
  have r := edited (t:=t+24) (opening c n j e) (by omega)
    (by unfold k station Key.tap Focus.station Key.address gate;omega) q.1
  rw [←show k=Key.tap (Focus.station (t+24)) by rfl,q.2,show ∀b:Bool,(b == false)=(!b) by decide] at r
  exact r

theorem secondaryClock :
    let t := c.P*n
    let k := Key.tap (station t)
    FieldBeat.clock (modified (board c n j e) (t+15) k) (FieldBeat.date (t+24)) false := by
  let t := c.P*n
  let k := Key.tap (station t)
  let x := board c n j e
  have a := (launchAt c n j e).launch.2
  obtain ⟨v,r,g,f⟩ := a.last
  obtain ⟨u,l,w,b,s⟩ := Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.toggleLast g.2 r f
  have z : Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.Last
      (flip (run (run (run x t) 8) 8) (k+1)) (station t) u :=
    ⟨g.1.alter (by unfold k t Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.place;omega),w⟩
  have q : Key.Open (run (flip (run x (t+15)) k) 9) (station t) false ∧
      run (flip (run x (t+15)) k) 9 k=true := by
    have h := a.ready.control.2.2.2
    rw [Int.add_sub_cancel] at h
    rw [run_add x t 15,show 15=8+7 by decide,run_add (run x t) 8 7,
      show 9=1+8 by rfl,run_add,
      show run (flip (run (run (run x t) 8) 7) k) 1=flip (run (run (run x t) 8) 8) (k+1)
        from h,←s]
    exact z.endAt l b
  have y := edited (t:=t+24) (opening c n j e) (by omega)
    (by unfold k station Key.tap Focus.station Key.address gate;omega) q.1
  rw [←show k=Key.tap (Focus.station (t+24)) by rfl,q.2] at y
  exact y

theorem heartbeat {w : Pulse.Word} (l : c.E+n=launch j w) (i : Nat) :
    let x := board c n j e
    let t := c.P*n
    let k := Key.tap (station t)
    let r := e=true ∧ w.head?=some true
    let d := FieldBeat.date (t+24)
    (Column.Heartbeat.breaks x i ↔ r ∧ i=d) ∧
    (FieldBeat.breaks (modified x (t+7) (k+1)) i ↔ ¬r ∧ i=d) ∧
    ¬FieldBeat.breaks (modified x (t+15) k) i := by
  have f := (launchAt c n j e).result.2
  rw [←run_add] at f
  have a := test (e:=e) l
  rw [f,negated] at a
  have z : tapSignal c n j e=true ↔ e=true ∧ w.head?=some true := a
  have p := (rawClock c n j e).time i
  have q := (primaryClock c n j e).time i
  have u := (secondaryClock c n j e).time i
  rw [z] at p
  rw [show ∀b : Bool,(!b)=true ↔ ¬b=true by decide,z] at q
  exact ⟨p,q,fun h => Bool.false_ne_true (u.mp h).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap

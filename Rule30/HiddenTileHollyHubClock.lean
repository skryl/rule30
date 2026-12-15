import Rule30.HiddenTileHollyHubAlarm

/-! The fixed sensor does not depend on live data except for one
high lost at each all-zero turn. Thus a repeated controller gives
a stationary oscillator on every run that stays nonempty. -/
namespace Rule30.HiddenTile.Holly.Home.Hub
open Fir (view)
open Recurrent (frame)

variable {x y z : Row} {i j : Value} {p : Program} {o : Op} {n t k : Nat}

theorem Round.landed (g : Round x i o y) :
    Held (view (run x 62361) 3312) (endTape y) (routeOut i (item o i)) := by
  have h := g.contact.read
  have e : frame (mouth x) 10=view (run x 62361) 3312 := by
    funext a;rw [frame,mouth,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

private theorem move {t u : Nat} {b : Int}
    (h : run (view (run x u) b) (t-u) (-850-b)=run (view (run z u) b) (t-u) (-850-b))
    (l : u≤t) : run x t sensor=run z t sensor := by
  rw [Fir.view_run,Fir.view_run,←run_add,←run_add,Nat.add_sub_of_le l,view,view,
    show b+(-850-b)= -850 by omega] at h
  exact h

theorem Round.equal (g : Round x i o y) (h : Round z j o y)
    (l : t≤69537) (r : t≠1291) : run x t sensor=run z t sensor := by
  by_cases a : t<325
  · exact sameWest g.base h.base (by unfold sensor;omega)
  by_cases b : t<965
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
    rw [resume,resume z]
    let b' := cold (arm 5752 (last o y))
    exact sameWest (Home.sent (y:=b') g).base (Home.sent (y:=b') h).base (by unfold sensor;omega)
  by_cases c : t≤59241
  · exact move (u:=965) (b:= -790)
      (g.signal.same h.signal (t:=t-965) (by omega) (by omega)) (by omega)
  by_cases d : t≤62218
  · apply move (u:=59241) (b:=4752) _ (by omega)
    exact behind (beforeGate o.carry) (y:=outlet o y) g.arrival h.arrival
      (by rw [beforeCost];omega) (by rw [beforeCost];decide)
  by_cases e : t≤62361
  · apply move (u:=62218) (b:=3378) _ (by omega)
    exact sameWest g.sent.base h.sent.base (by omega)
  apply move (u:=62361) (b:=3312) _ (by omega)
  exact behind afterGate (y:=y) g.landed h.landed
    (by rw [afterCost];omega) (by rw [afterCost];decide)

theorem Ready.compare (g : Ready x p n i) (h : Ready z p n j) (t : Nat) :
    run x t sensor≠run z t sensor ↔ t%period=1291 ∧
      decide (state (maps p) n i (t/period)≠4)≠decide (state (maps p) n j (t/period)≠4) := by
  have e : t=period*(t/period)+t%period := (Nat.div_add_mod _ _).symm
  by_cases q : t%period=1291
  · have b : t=mark (t/period) := by rw [q] at e;exact e
    conv => lhs;rw [b,g.pulse,h.pulse]
    rw [and_iff_right q]
  have a := (g.after (t/period)).round.equal (h.after (t/period)).round
    (t:=t%period) (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q
  have w : run x t sensor=run z t sensor := by
    conv => lhs;rw [e,run_add]
    conv => rhs;rw [e,run_add]
    exact a
  simp [q,w]

theorem Ready.forever (g : Ready x p 0 i) (r : Repeats p 0 k)
    (h : ∀a,state (maps p) 0 i a≠4) (t : Nat) :
    run x (t+period*k) sensor=run x t sensor := by
  let a := t/period
  have e : t=period*a+t%period := (Nat.div_add_mod _ _).symm
  have s := g.after a
  have z := g.after (a+k)
  rw [Nat.zero_add] at s z
  have v : Repeats p a k := ⟨r.1,fun w _ => r.2 w (by omega)⟩
  have w : Ready (orbit x (a+k)) p a (state (maps p) 0 i (a+k)) := by
    rw [Ready,←v.same];exact z
  have l : t+period*k=period*(a+k)+t%period := by rw [Nat.mul_add];omega
  by_cases q : t%period=1291
  · have t0 : t=mark a := by rw [q] at e;exact e
    have t1 : t+period*k=mark (a+k) := by rw [q] at l;exact l
    rw [t1,t0,g.pulse,g.pulse,decide_eq_true (h _),decide_eq_true (h _)]
  conv => lhs;rw [l,run_add]
  conv => rhs;rw [e,run_add]
  exact w.round.equal s.round (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q

end Rule30.HiddenTile.Holly.Home.Hub

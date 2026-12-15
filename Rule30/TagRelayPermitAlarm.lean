import Rule30.TagRelayPermitPeriod

/-! Two fixed detectors for the permit receiver. The column proof only
uses the initial part of each return. It will also cover every vertical
window straddling a change to the permit. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home

abbrev Trace := Nat → Row
def heard (r : Trace) (t : Nat) := ∀u,u<18080 → r (t+u) sensor=beat 0 u

structure Cover (r : Trace) (s : Nat → Value) : Prop where
  hears : ∀k u, u≤52117 → r (anchor k+u) sensor=beat (label (s k)) u
  blank : ∀k, r (period*k+902) sensor=false
  shows : ∀k, s k=4 → detector.fires (r (anchor k))

variable {x y : Row} {i j a : Value} {p : Script} {n t k : Nat}
    {r : Trace} {s : Nat → Value}

theorem Cover.pulse (g : Cover r s) (k : Nat) :
    r (mark k) sensor=decide (s k≠4) := by
  rw [show mark k=anchor k+326 by unfold anchor mark;omega,g.hears k _ (by decide)]
  exact (by decide : ∀u : Value,beat (label u) 326=decide (u≠4)) _

private theorem Cover.excluded (g : Cover r s) (h : heard r t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (s k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears _ _ (by omega)]
  intro b
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,g.blank]

theorem Cover.vertical (g : Cover r s) (t : Nat) :
    heard r t ↔ ∃k,t=anchor k ∧ s k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t-965)/period
    have a : anchor k≤t ∧ t<anchor (k+1) := by unfold k anchor period;omega
    have b : t≤anchor k+51791 := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h a.2 (by unfold anchor period at *;omega)
    have w := sync (label (s k)) (t-anchor k) (by
      intro j
      rw [←g.hears _ _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.1]
      exact h _ (by omega))
    exact ⟨k,by omega,distinct _ _ w.2⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [g.hears _ _ (by omega),e]
  rfl

theorem Cover.fires (g : Cover r s) (h : heard r t) : detector.fires (r t) := by
  obtain ⟨k,rfl,e⟩ := (g.vertical t).mp h
  exact g.shows k e

theorem Round.blank (g : Round x i a y) : run x 902 sensor=false := by
  have w := (Home.sent (y:=cold (arm 5752 (last a y))) g).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j l u
    rw [w _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Round.shows (g : Round x 4 a y) : detector.fires (run x 965) := by
  have q : Launched (start x) 5752 0 (last a y) := g.signal
  rw [Home.fires]
  intro j l u
  change start x j=Home.signal j
  rw [Home.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have w := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at w

theorem Ready.cover (g : Ready x p n i) : Cover (run x) (state (maps p) n i) where
  hears k u l := by
    have e := (g.after k).round.signal.free.hears (t:=u) (by unfold rail;omega)
    rw [start,Fir.view_run,Fir.view,Home.orbit,←run_add _ (period*k),←run_add] at e
    exact e
  blank k := by rw [run_add];exact (g.after k).round.blank
  shows k l := by
    have e := (g.after k).round
    rw [l] at e
    rw [anchor,run_add]
    exact e.shows

theorem Ready.vertical (g : Ready x p n i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 := g.cover.vertical _

theorem Ready.spatial (g : Ready x p n i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ state (maps p) n i k=4 :=
  ⟨fun h => (g.vertical t).mp (confirmed h),fun h => g.cover.fires ((g.vertical t).mpr h)⟩

theorem Ready.compare (g : Ready x p n i) (h : Ready y p n j) (t : Nat) :
    run x t sensor≠run y t sensor ↔ t%period=1291 ∧
      decide (state (maps p) n i (t/period)≠4)≠decide (state (maps p) n j (t/period)≠4) := by
  have e : t=period*(t/period)+t%period := (Nat.div_add_mod _ _).symm
  by_cases q : t%period=1291
  · have b : t=mark (t/period) := by rw [q] at e;exact e
    conv => lhs;rw [b,g.cover.pulse,h.cover.pulse]
    rw [and_iff_right q]
  have a := (g.after (t/period)).round.equal (h.after (t/period)).round
    (t:=t%period) (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q
  have w : run x t sensor=run y t sensor := by
    conv => lhs;rw [e,run_add]
    conv => rhs;rw [e,run_add]
    exact a
  simp [q,w]

theorem Ready.forever (g : Ready x p 0 i) (h : Repeated p 0 k)
    (l : ∀a,state (maps p) 0 i a≠4) (t : Nat) :
    run x (t+period*k) sensor=run x t sensor := by
  let a := t/period
  have e : t=period*a+t%period := (Nat.div_add_mod _ _).symm
  have u := g.after a
  have z := g.after (a+k)
  rw [Nat.zero_add] at u z
  have v : Repeated p a k := ⟨h.1,fun w _ => h.2 w (by omega)⟩
  have w : Ready (Home.orbit x (a+k)) p a (state (maps p) 0 i (a+k)) := by
    rw [Ready,←v.same];exact z
  have b : t+period*k=period*(a+k)+t%period := by rw [Nat.mul_add];omega
  by_cases q : t%period=1291
  · have t0 : t=mark a := by rw [q] at e;exact e
    have t1 : t+period*k=mark (a+k) := by rw [q] at b;exact b
    rw [t1,t0,g.cover.pulse,g.cover.pulse,decide_eq_true (l _),decide_eq_true (l _)]
  conv => lhs;rw [b,run_add]
  conv => rhs;rw [e,run_add]
  exact w.round.equal u.round (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<period))) q

end Rule30.TagRelay.Permit

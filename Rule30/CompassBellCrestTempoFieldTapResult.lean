import Rule30.CompassBellCrestTempoFieldTapClock

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (Clock)
open Plan (Target)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field (uses)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def permit (p : Target) (j : Nat) := decide (Queue.phase p.prog j=p.mark)
def date (t : Nat) := 315+209*(t+24)

variable {c : Clock} {n j k : Nat} {e : Bool} {p : Target} {w : Pulse.Word}

theorem negated (b : Bool) : (!b)=false ↔ b=true := by cases b <;> decide

theorem test (l : c.E+n=launch j w) :
    run (board c n j e) (c.P*n+24) (Key.tap (station (c.P*n)))=false ↔
      e=true ∧ w.head?=some true := by
  have a := (launchAt c n j e).result.2
  rw [←run_add,←show input (c.P*n)=Key.tap (station (c.P*n))+13 from rfl,
    value] at a
  rw [a,Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.hit,←Key.head l]
  exact (show ∀ a b c : Bool,(!(a && (b==c)))=false ↔ a=true ∧ c=b by decide) _ _ _

theorem hears (l : c.E+n=launch j w) :
    rings (board c n j e) ↔ e=true ∧ w.head?=some true := by
  rw [Key.exact (Key.starting (base c n j e)) (opening c n j e),test l]

theorem qualified {s : CTS.Config p.prog} (l : c.E+n=launch j s.tape)
    (a : s.phase=Queue.phase p.prog j) :
    Prefix.alarm.eventually (board c n j (permit p j)) ↔ p.marked s := by
  rw [Prefix.hears,hears l,Target.marked,permit,decide_eq_true_eq,a]

theorem firstReport (l : c.E+n=launch j w) (g : e=true ∧ w.head?=some true) :
    first (board c n j e) (date (c.P*n)) := by
  rw [show date (c.P*n)=c.P*n+24+3+26*(station (c.P*n)+2) by
    unfold date station Focus.station;omega]
  exact Key.sent (Key.starting (base c n j e)) (opening c n j e) ((test l).mpr g)

theorem unique (c : Clock) (n j : Nat) (e : Bool) (t : Nat) :
    Key.event (run (board c n j e) t) ↔ t=c.P*n+24 := by
  constructor
  · rintro ⟨_,_,g⟩
    exact (Key.unique (Key.starting (base c n j e)) g (opening c n j e)).1
  rintro rfl
  exact ⟨_,_,opening ..⟩

theorem state (h : c.P=2^k) {s : CTS.Config p.prog} (l : c.E+n=launch j s.tape)
    (a : s.phase=Queue.phase p.prog j) :
    let q := clock c n j (permit p j) k h
    q.State s n ∧ (q.Mark p.prog.size p.mark.val (q.row n) ↔ p.marked s) ∧
      (Prefix.alarm.eventually q.x ↔ p.marked s) := by
  have b : (clock c n j (permit p j) k h).State s n := ⟨j,a,l⟩
  exact ⟨b,((clock c n j (permit p j) k h).mark (p:=p) b).symm,qualified l a⟩

theorem probes (l : c.E+n=launch j w) :
    let y := board c n j e
    let t := c.P*n
    let u := Key.tap (station t)
    let x := run y t
    let a := run x 8
    let b := Rule30.step (flip (run x 7) (u+1))
    run x 7 (u+1)=false ∧ b=flip a (u+2) ∧
      (a (u+7)=false ↔ e=true ∧ w.head?=some true) ∧
      uses a (u+1) 6 ∧ ¬uses b (u+1) 6 ∧
      (run a 7 u=true ↔ e=true ∧ w.head?=some true) ∧ run b 7 u=false := by
  obtain ⟨f,g,h,o,r,s,t⟩ := (launchAt c n j e).second
  have z := (launchAt c n j e).result.2
  rw [←run_add] at z
  have m := test (e:=e) l
  rw [z,negated] at m
  exact ⟨f,h,by rw [g,negated];exact m,o,r,by rw [s];exact m,t⟩

theorem diagnostic (l : c.E+n=launch j w) :
    let y := board c n j e
    let t := c.P*n
    let u := Key.tap (station t)
    (rings (flip (run y (t+7)) (u+1)) ↔ ¬(e=true ∧ w.head?=some true)) ∧
      ¬rings (flip (run y (t+15)) u) := by
  have g := launchAt c n j e
  have m : 24≤station (c.P*n) := by unfold station Focus.station;omega
  have a := g.reverse m
  rw [Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap.routeAt g m] at a
  have z := g.result.2
  rw [←run_add] at z
  have b := test (e:=e) l
  rw [z,negated] at b
  rw [b] at a
  dsimp only
  rw [run_add,run_add]
  exact ⟨a,g.suppress m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap

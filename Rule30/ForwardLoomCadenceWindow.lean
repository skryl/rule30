import Rule30.ForwardLoomCadenceShift

/-! For a translated opening, a single exposed cell controls
the first loss of the stationary clock, with a one-site veto. -/
namespace Rule30.ForwardLoom.Cadence.Window
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat
open Quick.Seven.Library.Steer.Back (repair restore)

variable {x : Row} {t a : Nat}

theorem starts (h : Window x t a) : Key.begins x := Key.starting h.armed.1

theorem signal (h : Window x t a) :
    rings x ↔ run x t (Key.tap a)=true := Key.exact h.starts h.openAt

theorem high (h : Window x t a) (e : run x t (Key.tap a)=true) : Rotor.Front.Pair.Compass.Queue.Flare.first x (miss t a+1) := by
  rw [show miss t a+1=t+3+26*(a+2) by unfold miss;omega]
  exact Key.sent h.starts h.openAt e

theorem exact (h : Window x t a) (u : Nat) :
    Rotor.Front.Pair.Compass.Queue.Flare.first x u ↔ u=miss t a+1 ∧ run x t (Key.tap a)=true := by
  constructor
  · intro g
    have e := h.signal.mp g.rings
    exact ⟨g.unique (h.high e),e⟩
  rintro ⟨rfl,e⟩
  exact h.high e

theorem date (h : Window x t a) (u : Nat) :
    breaks x u ↔ u=miss t a ∧ run x t (Key.tap a)=true := by
  rw [first_miss h.armed,h.exact,Nat.succ.injEq]

theorem event (h : Window x t a) :
    (∃u,lost x u) ↔ run x t (Key.tap a)=true :=
  (Column.Heartbeat.event h.armed).trans h.signal

theorem stable (h : Window x t a) (e : run x t (Key.tap a)=false) :
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  rhythm h.armed (by rw [h.signal,e];decide)

theorem prior (h : Window x t a) {u : Nat} (l : u<miss t a) : run x u 2=pulse u := by
  cases e : run x t (Key.tap a) with
  | false => exact (h.stable e).2.1 _
  | true =>
    rw [(clock h.armed (h.high e)).2.1 _ l,Column.Heartbeat.pattern]
    rfl

theorem veto (h : Window x t a) (e : run x t (Key.tap a)=true) :
    let y := Copy.flip (run x t) (Key.tap a)
    ¬rings y ∧ ∀u,Spark.Gate.patched x y t u 2=pulse u := by
  let y := Copy.flip (run x t) (Key.tap a)
  have f : Key.Open y a true := Key.preserved h.openAt
    (fun i l => by unfold y;rw [Copy.flip,if_neg (by omega)])
  have g : y (Key.tap a)=false := by rw [show y=Copy.flip _ _ from rfl,Copy.flip,if_pos rfl,e];rfl
  let z := repair x t (Key.tap a) y
  have p : run z t=y := (restore (x:=x) (r:=Key.tap a) (t:=t) (y:=y)
    (fun i l => by unfold y;rw [Copy.flip,if_neg (by omega)])).1
  have b : Window z t a := ⟨by rw [p];exact f,h.far,h.phase⟩
  refine ⟨fun r => Bool.false_ne_true (g.symm.trans ((Key.atRest f).mp r)),?_⟩
  intro u
  unfold Spark.Gate.patched
  split
  · exact h.prior (by unfold miss;omega)
  change run y (u-t) 2=pulse u
  rw [←p,←run_add,Nat.add_sub_of_le (by omega)]
  exact (b.stable (by rw [p,g])).2.1 _

end Rule30.ForwardLoom.Cadence.Window

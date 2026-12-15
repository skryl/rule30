import Rule30.ForwardLoomSparkLayout

/-! At a fixed active-high opening the loss of one beat at
site 2 and the spatial word at sites −2 through 1 have consecutive
dates. Detection needs no clock phase or launch count. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat

def miss (t : Nat) := 314+209*t
def Gate (x : Row) (t : Nat) := Key.Open (run x t) (Focus.station t) true

namespace Gate
variable {x : Row} {t : Nat}

theorem armed (h : Gate x t) : Armed x (site 0) := Column.prepared h

theorem starts (h : Gate x t) : Key.begins x := Key.starting h.armed.1

theorem signal (h : Gate x t) :
    rings x ↔ run x t (probe t)=true := Key.exact h.starts h

theorem high (h : Gate x t) (e : run x t (probe t)=true) : first x (miss t+1) := by
  rw [show miss t+1=t+3+26*(Focus.station t+2) by unfold miss Focus.station;omega]
  exact Key.sent h.starts h e

theorem exact (h : Gate x t) (u : Nat) :
    first x u ↔ u=miss t+1 ∧ run x t (probe t)=true := by
  constructor
  · intro g
    have e := h.signal.mp g.rings
    exact ⟨g.unique (h.high e),e⟩
  rintro ⟨rfl,e⟩
  exact h.high e

theorem date (h : Gate x t) (u : Nat) :
    breaks x u ↔ u=miss t ∧ run x t (probe t)=true := by
  rw [first_miss h.armed,h.exact,Nat.succ.injEq]

theorem event (h : Gate x t) :
    (∃u,lost x u) ↔ run x t (probe t)=true :=
  (Column.Heartbeat.event h.armed).trans h.signal

theorem stable (h : Gate x t) (e : run x t (probe t)=false) :
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  rhythm h.armed (by rw [h.signal,e];decide)

theorem prior (h : Gate x t) {u : Nat} (l : u<miss t) : run x u 2=pulse u := by
  cases e : run x t (probe t) with
  | false => exact (h.stable e).2.1 _
  | true =>
    rw [(clock h.armed (h.high e)).2.1 _ l,Column.Heartbeat.pattern]
    rfl

theorem lostBeat (h : Gate x t) :
    pulse (miss t)=true ∧ run x (miss t) 2=(!(run x t (probe t))) := by
  have a : pulse (miss t)=true := by
    rw [pulse,show miss t%11=6 by unfold miss;omega]
    decide
  refine ⟨a,?_⟩
  cases e : run x t (probe t) with
  | false => rw [(h.stable e).2.1,a];rfl
  | true => exact (clock h.armed (h.high e)).2.2.2

end Gate
end Rule30.ForwardLoom.Spark

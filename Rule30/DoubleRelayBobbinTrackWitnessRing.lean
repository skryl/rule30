import Rule30.DoubleRelayBobbinTrackWitnessSchedule

/-! Exact sparse one-column replacement of the external tape execution. On a genuine compiled input, reports occur at the same ordinary ticks including the earliest one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

/-- Two predetermined observation positions per command, through the
proposed rank. There is no simulation of the cyclic tag rule here. -/
def ring (p : CTS.Program) (g : Nat) (C : Column) (t : Nat) :=
  let n := rank p t
  let w := guess p t
  decide (w.length≤n) && decide (1000000*last p g n<t) &&
    passes p g C w && test p g C w t

variable {p : CTS.Program} {g n t : Nat} {w : Word} {C D : Column}

theorem only (h : Retry.Sparse.Agrees p g C D (rank p t)) :
    ring p g C t=ring p g D t := by
  by_cases e : (guess p t).length≤rank p t
  · simp only [ring,Locator.Probe.sparse (covers e h),sparse h]
  simp [ring,e]

theorem past (h : ∀j<t,C j=D j) : ring p g C t=ring p g D t := by
  by_cases l : 1000000*last p g (rank p t)<t
  · exact only (window fun i j => h i (by omega))
  simp [ring,l]

theorem on_field (q : p.size=8) :
    ring p g (column (field p g w)) t=true ↔
    w.length≤rank p t ∧ 1000000*last p g (rank p t)<t ∧ guess p t=w ∧ present p w t := by
  simp only [ring,Bool.and_eq_true,decide_eq_true_eq,Locator.Probe.authenticated]
  constructor
  · rintro ⟨⟨⟨c,d⟩,a⟩,b⟩
    rw [a] at c b
    rw [equivalent,Locator.checked q] at b
    exact ⟨c,d,a,b⟩
  rintro ⟨c,d,a,b⟩
  rw [a,equivalent,Locator.checked q]
  exact ⟨⟨⟨c,d⟩,rfl⟩,b⟩

theorem precise {P v : Word} (l : 1<v.length)
    (h : g≤(Queue.panel (Latch.table P)).P) :
    ring (Latch.table P) g (column (field (Latch.table P) g (Weave.input v))) t=true ↔
    ∃n,Latch.Sensor.event P v n t := by
  rw [on_field (by rfl)]
  constructor
  · exact fun z => z.2.2.2
  rintro ⟨n,e⟩
  have u := Locator.Probe.consumed l e
  have a := (Origin.current (p:=Latch.table P) (w:=Weave.input v) e rfl).1
  rw [Locator.at_rank (p:=Latch.table P) (w:=Weave.input v) rfl e]
  exact ⟨u,before a u h,(a.strobes.full u).2,n,e⟩

theorem same {P v : Word} (l : 1<v.length)
    (h : g≤(Queue.panel (Latch.table P)).P) (t : Nat) :
    ring (Latch.table P) g (column (field (Latch.table P) g (Weave.input v))) t =
    Locator.Probe.ring (Latch.table P) g (column (field (Latch.table P) g (Weave.input v))) t :=
  Bool.eq_iff_iff.mpr ((precise l h).trans (Locator.Probe.precise l h).symm)

end Rule30.DoubleRelay.Bobbin.Track.Witness

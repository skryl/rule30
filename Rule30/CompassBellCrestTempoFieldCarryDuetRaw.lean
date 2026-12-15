import Rule30.CompassBellCrestTempoFieldCarryDuet
import Rule30.CompassBellCrestTempoFieldCarryPing

/-! The two Ping taps on the one stationary cell remain valid through either
diagnostic edit. The old operand is visible in its primer, and the new result
is visible in its response. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


open Ping (sensitive)

structure Track (r : Nat → Row) (m v : Menu) : Prop where
  operand : ∀k,Ping.atSite r (pulse k-793)=(!m k)
  result : ∀k,Ping.atSite r (pulse k)=(!emits v false k)
  same : ∀j i,i<period → ¬sensitive i → Ping.atSite r (period*j+i)=Ping.atSite Lilt.background i

variable {m v : Menu} {k t i j : Nat} {r : Nat → Row} {e f : Bool}

theorem usual (m : Menu) : Track (run (Choral.initial m false)) m m := by
  have l := (Choral.activated m false).1
  refine ⟨Ping.input l,?_,?_⟩
  · intro k
    rw [Ping.reply l,(Choral.activated m false).2]
  intro j i q p
  unfold Ping.atSite
  rw [run_add]
  change run (Recur.gate (Choral.initial m false) j) i HiddenTile.Oak.station=
    run (Choral.seed []) i HiddenTile.Oak.station
  have h := (l.live j).1
  have g := (Choral.loaded []).1
  by_cases a : i=8437
  · rw [a,show 8437=7514+923 by decide,Echo.primer h (by decide),Echo.primer g (by decide)]
    cases m j <;> decide +kernel
  by_cases b : i=8439
  · rw [b,show 8439=7514+925 by decide,Echo.primer h (by decide),Echo.primer g (by decide)]
    cases m j <;> decide +kernel
  exact Echo.stable h g (by omega) (fun u => p ⟨u,a,b⟩)

theorem trial (h : Tap.Changes m v k e f) :
    Track (Tap.trace (Choral.initial m false) k e f) m v := by
  have l := (Choral.activated m false).1
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases g : j≤k
    · rw [Ping.atSite,Echo.unchanged l k e f (by unfold pulse Recur.anchor period;omega)]
      simpa only [Ping.atSite] using (usual m).operand j
    rw [Ping.atSite,Lilt.future h (by unfold pulse Recur.anchor period;omega),h.elsewhere j (by omega)]
    simpa only [Ping.atSite] using (usual v).operand j
  · intro j
    by_cases g : j<k
    · rw [Ping.atSite,Echo.unchanged l _ _ _ (by unfold pulse Recur.anchor period;omega),
        ←show emits m false j=emits v false j from h.before _ (by omega)]
      exact (usual _).result j
    exact (Lilt.future h (by unfold pulse Recur.anchor period;omega)).trans ((usual _).result _)
  intro j i q p
  by_cases a : period*j+i<Recur.anchor k
  · exact (Echo.unchanged l _ _ _ (by omega)).trans ((usual _).same _ _ q p)
  exact (Lilt.future h (by omega)).trans ((usual _).same _ _ q p)

theorem Track.locate (h : Track r m v) (d : Ping.changed r t j) :
    ∃k i,j≤k ∧ t=period*k+i ∧ i<period ∧ sensitive i := by
  let k := t/period
  let i := t%period
  have q : j≤k ∧ t=period*k+i ∧ i<period ∧ t-period*j=period*(k-j)+i := by
    have := d.1
    unfold i k period at *
    omega
  refine ⟨k,i,q.1,q.2.1,q.2.2.1,?_⟩
  apply Classical.byContradiction
  intro p
  apply d.2
  rw [q.2.2.2,q.2.1,h.same _ _ q.2.2.1 p,h.same _ _ q.2.2.1 p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet

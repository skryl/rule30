import Rule30.CompassBellCrestTempoFieldCarryEchoGeneral

/-! Two changing bits a fixed distance apart identify the turn phase.
The same Rule 30 cell shows the input and the response, 793 ticks apart. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Lilt (pulse)

variable {m : Menu} {x : Row} {r : Nat → Row} {a : Bool} {t i j k n : Nat}

def atSite (r : Nat → Row) (t : Nat) := r t Oak.station
def changed (r : Nat → Row) (t n : Nat) :=
  period*n≤t ∧ atSite r t≠atSite r (t-period*n)

theorem input (h : Choral.Loaded m 0 x) (k : Nat) :
    atSite (run x) (pulse k-793)=(!m k) := by
  rw [atSite,show pulse k-793=period*k+(7514+921) by unfold pulse;omega,run_add]
  rw [show run x (period*k)=Recur.gate x k by rfl,Echo.primer (h.live k).1 (by decide)]
  cases m k <;> decide +kernel

theorem reply (h : Choral.Loaded m 0 x) (k : Nat) :
    atSite (run x) (pulse k)=(!emits m (x 0) k) := by
  rw [atSite,show pulse k=Recur.anchor k+44 by unfold pulse Recur.anchor;omega,
    h.signals k 44 (by decide)]
  cases emits m (x 0) k <;> decide +kernel

def sensitive (t : Nat) := Echo.hazard t ∧ t≠8437 ∧ t≠8439

theorem isolated (l : sensitive i) (g : sensitive j)
    (p : i<period) (q : j<period)
    (e : (period*k+i)+793=period*n+j) : i=8435 ∧ j=9228 := by
  unfold sensitive Echo.hazard Recur.gap at l g
  unfold period at p q e
  omega

theorem possible (h : Choral.Loaded m 0 x) (l : i<period)
    (d : atSite (run x) (period*j+i)≠atSite (run x) (period*k+i)) :
    sensitive i := by
  unfold atSite at d
  rw [run_add,run_add x (period*k)] at d
  change run (Recur.gate x j) i Oak.station≠run (Recur.gate x k) i Oak.station at d
  have c := (h.live j).1
  have b := (h.live k).1
  have g : Echo.hazard i := Classical.byContradiction fun z =>
    d (Echo.stable c b (by omega) z)
  refine ⟨g,?_,?_⟩
  · rintro rfl
    apply d
    rw [show 8437=7514+923 by decide,Echo.primer c (by decide),Echo.primer b (by decide)]
    cases m j <;> cases m k <;> decide +kernel
  rintro rfl
  apply d
  rw [show 8439=7514+925 by decide,Echo.primer c (by decide),Echo.primer b (by decide)]
  cases m j <;> cases m k <;> decide +kernel

theorem locate (h : Choral.Loaded m 0 x) (d : changed (run x) t n) :
    ∃k i,n≤k ∧ t=period*k+i ∧ i<period ∧ sensitive i := by
  let k := t/period
  let i := t%period
  have l : n≤k ∧ t=period*k+i ∧ i<period ∧ t-period*n=period*(k-n)+i := by
    have := d.1
    unfold i k period at *
    omega
  refine ⟨k,i,l.1,l.2.1,l.2.2.1,possible h l.2.2.1 (j:=k) (k:=k-n) ?_⟩
  rw [←l.2.1,←l.2.2.2]
  exact d.2

theorem synced (h : Choral.Loaded m 0 x) (l : 793≤t)
    (p : changed (run x) (t-793) i) (q : changed (run x) t j) :
    ∃k,i≤k ∧ j≤k ∧ t=pulse k := by
  obtain ⟨u,b,v,f,g,s⟩ := locate h p
  obtain ⟨k,c,w,a,e,r⟩ := locate h q
  have z := isolated s r g e (k:=u) (n:=k) (by omega)
  exact ⟨k,by unfold period at *;omega,w,by unfold pulse;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping

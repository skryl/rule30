import Rule30.CompassBellCrestTempoFieldCarryAltoToggle

/-! Six raw samples distinguish ordinary joint-high onsets from the terminal oscillator, even during the handoff. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def liveAt (r : Nat → Row) (t : Nat) :=
  Ping.atSite r (t+77)=false ∧ Ping.atSite r (t+91)=true
def onset (r : Nat → Row) (t : Nat) := Ping.test r 1 t ∧ liveAt r t

variable {m : Menu} {n t k : Nat} {r : Nat → Row} {s : Bool}

theorem End.only (h : End r n s) (p : liveAt r t) : t+23≤Recur.anchor n := by
  apply Nat.le_of_not_gt
  intro g
  apply h.quiet (t:=t+77) (by omega)
  rw [diff,p.1,show t+77+14=t+91 by omega,p.2];decide

theorem openAt (m : Menu) (k : Nat) :
    liveAt (run (Choral.initial m false)) (pulse k) := by
  have g := Choral.independent m false k
  rw [liveAt,Ping.atSite,Ping.atSite,
    show pulse k+77=Recur.anchor k+121 by unfold pulse Recur.anchor;omega,
    show pulse k+91=Recur.anchor k+135 by unfold pulse Recur.anchor;omega,
    g _ (by decide),g _ (by decide)]
  cases emits m false k <;> decide +kernel

theorem transfer (m : Menu) {d : Nat} (l : t+23≤Recur.anchor n) :
    Ping.test (run (start m n)) d t ↔ Ping.test (run (Choral.initial m false)) d t := by
  simp only [Ping.test,column m l,column m (show t-793+23≤Recur.anchor n by omega),
    column m (show t-793-period*d+23≤Recur.anchor n by omega),
    column m (show t-period*(d+1)+23≤Recur.anchor n by omega)]

theorem pings (w : Word) (t : Nat) :
    onset (system w) t ↔
      ∃k,k<Coda.last w 1 ∧ t=pulse k ∧ Coda.visit w k ∧ ¬Coda.visit w (k-1) ∧ 2≤k := by
  have p (k : Nat) : Choral.raw (Duet.row w) k=true ↔ Coda.visit w k :=
    (Duet.visits w k).2.2.2.2.symm
  have b : Ping.test (run (Choral.initial (Coda.controls w) false)) 1 t ↔
      ∃k,t=pulse k ∧ Coda.visit w k ∧ ¬Coda.visit w (k-1) ∧ 2≤k := by
    change Ping.test (run (Duet.row w)) 1 t ↔ _
    rw [Duet.row,Duet.ping]
    unfold Duet.row at p
    simp only [p]
  constructor
  · rintro ⟨q,g⟩
    have l := (regular w).2.only g
    rw [system,launch,row,transfer _ l,b] at q
    obtain ⟨k,rfl,a⟩ := q
    exact ⟨k,by unfold pulse Recur.anchor period at l;omega,rfl,a⟩
  rintro ⟨k,l,rfl,a⟩
  rw [system,launch,row,onset,transfer _ (by unfold pulse Recur.anchor period;omega),b]
  refine ⟨⟨_,rfl,a⟩,?_⟩
  rw [liveAt,column _ (by unfold pulse Recur.anchor period;omega),
    column _ (by unfold pulse Recur.anchor period;omega)]
  exact openAt _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto

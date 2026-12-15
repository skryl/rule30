import Rule30.CompassBellCrestTempoFieldCarryAltoPrefix

/-! The last mismatch at lag fourteen is exactly 54 ticks after the final anchor. A bounded one-column test finds it for every input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def diff (r : Nat → Row) (t : Nat) := Ping.atSite r t≠Ping.atSite r (t+14)
def finalBreak (r : Nat → Row) (t : Nat) := diff r t ∧ ∀u,t<u → u≤t+period → ¬diff r u

def Covered (r : Nat → Row) (n : Nat) (s : Bool) :=
  (∀k,k<n → diff r (Recur.anchor k+54)) ∧ End r n s

variable {r : Nat → Row} {s : Bool} {n t k : Nat}

theorem normal (m : Menu) (k : Nat) :
    diff (run (Choral.initial m false)) (Recur.anchor k+54) := by
  have g := Choral.independent m false k
  rw [diff,Ping.atSite,Ping.atSite,Nat.add_assoc,g _ (by decide),g _ (by decide)]
  cases emits m false k <;> decide +kernel

theorem regular (w : Word) :
    Covered (run (code.row w)) (Coda.last w 1) (Chime.root (Trill.seq w)) := by
  rw [launch]
  refine ⟨?_,endpoint w⟩
  intro k l
  rw [row,diff,column _ (by unfold Recur.anchor period;omega),
    column _ (by unfold Recur.anchor period;omega)]
  exact normal _ _

theorem End.quiet (h : End r n s) (l : Recur.anchor n+54<t) : ¬diff r t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Recur.anchor n≤t by omega)
  rw [diff,Nat.add_assoc,h.atSite,h.atSite,h.1.stable (by omega),h.1.stable (by omega),
    show phase (i+14)=phase i by unfold phase;omega]
  simp

theorem End.peak (h : End r n s) : diff r (Recur.anchor n+54) := by
  rw [diff,Nat.add_assoc,h.atSite,h.atSite]
  exact h.1.last

theorem Covered.dense (h : Covered r n s) (l : t≤Recur.anchor n+54) :
    ∃u,t≤u ∧ u<t+period ∧ diff r u := by
  let j := (t+period-9239)/period
  have p : j≤n ∧ t≤Recur.anchor j+54 ∧ Recur.anchor j+54<t+period := by
    unfold j Recur.anchor period at *;omega
  refine ⟨_,p.2.1,p.2.2,?_⟩
  rcases Nat.eq_or_lt_of_le p.1 with rfl|q
  · exact h.2.peak
  exact h.1 _ q

theorem Covered.final (h : Covered r n s) (t : Nat) :
    finalBreak r t ↔ t=Recur.anchor n+54 := by
  constructor
  · rintro ⟨p,q⟩
    apply Nat.le_antisymm (Nat.le_of_not_gt (fun l => h.2.quiet l p))
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨i,a,b,c⟩ := h.dense (t:=t+1) l
    exact q _ a (by omega) c
  rintro rfl
  exact ⟨h.2.peak,fun _ l _ => h.2.quiet l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto

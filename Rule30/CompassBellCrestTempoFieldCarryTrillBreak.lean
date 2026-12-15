import Rule30.CompassBellCrestTempoFieldCarryTrillEdit

/-! Detect the end of stationary service from one column. No tape, width, count or launch phase enters the test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)


def differs (r : Nat → Row) (t : Nat) :=
  Ping.atSite r t≠Ping.atSite r (t+303)

def finalBreak (r : Nat → Row) (t : Nat) :=
  differs r t ∧ ∀u,t<u → u≤t+period → ¬differs r u

def endLag (s : Bool) : Nat := if s then 48 else 7

def Covered (r : Nat → Row) (n : Nat) (s : Bool) :=
  (∀k,k≤n → Coda.active r (pulse k)) ∧
    ∀i,Ping.atSite r (Recur.anchor n+i)=Oak.wave s i

variable {r : Nat → Row} {s : Bool} {n k t : Nat} {m : Menu}

theorem regular (m : Menu) (n : Nat) :
    Covered (run (Coda.start m n)) n (emits m false n) := by
  refine ⟨?_,(Coda.endPoint _ _).wave⟩
  intro k l
  rw [Coda.active,Coda.column _ (by unfold Coda.reach Recur.anchor pulse period;omega),
    Coda.column _ (by unfold Coda.reach Recur.anchor pulse period;omega)]
  exact Coda.openAt (Choral.activated _ _).1 _

theorem modified (m : Menu) (e f : Bool) (l : k<n) :
    Covered (Tap.trace (Coda.start m n) k e f) n (Recur.flip (emits m false n) e f) := by
  refine ⟨?_,Coda.traceEnd _ _ _ l⟩
  intro i p
  rw [Coda.active,Coda.traced _ _ _ (by omega) (by unfold Coda.reach Recur.anchor pulse period;omega),
    Coda.traced _ _ _ (by omega) (by unfold Coda.reach Recur.anchor pulse period;omega)]
  exact Coda.activeEdit _ _ _ _ _

theorem Covered.primer (h : Covered r n s) (l : k≤n) :
    differs r (period*k+8132) := by
  have p := h.1 _ l
  rw [Coda.active,show pulse k-1096=period*k+8132 by unfold pulse;omega,
    show pulse k-793=period*k+8132+303 by unfold pulse;omega] at p
  exact Ne.symm p

theorem Covered.wave (h : Covered r n s) (i : Nat) :
    differs r (Recur.anchor n+i) ↔ Oak.wave s i≠Oak.wave s (i+303) := by
  rw [differs,Nat.add_assoc,h.2,h.2]

theorem peak (s : Bool) :
    Oak.wave s (endLag s)≠Oak.wave s (endLag s+303) ∧
    ((Oak.wave s (endLag s-3)≠Oak.wave s (endLag s-3+303)) ↔ s=false) := by
  cases s <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem none (s : Bool) : ∀i : Fin 53,endLag s<i.val →
    Oak.wave s i.val=Oak.wave s (i.val+303) := by
  cases s <;> decide +kernel

theorem Covered.quiet (h : Covered r n s) (l : Recur.anchor n+endLag s<t) :
    ¬differs r t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Recur.anchor n≤t by omega)
  rw [h.wave]
  intro q
  apply q
  by_cases a : i<53
  · exact none s ⟨i,a⟩ (by dsimp only;omega)
  rw [Oak.wave,if_neg a,Oak.wave,if_neg (by omega),stock,stock]
  exact bit.same (by omega)

theorem Covered.final (h : Covered r n s) (t : Nat) :
    finalBreak r t ↔ t=Recur.anchor n+endLag s := by
  have a := (h.wave (endLag s)).mpr (peak _).1
  constructor
  · rintro ⟨p,q⟩
    apply Nat.le_antisymm (Nat.le_of_not_gt (fun l => h.quiet l p))
    apply Nat.le_of_not_gt
    intro l
    by_cases b : period*n+8132≤t
    · exact q _ (by omega) (by cases s <;> unfold Recur.anchor endLag period at * <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega) a
    let j := (t+period-8132)/period
    have d : j≤n ∧ t<period*j+8132 ∧ period*j+8132≤t+period := by
      unfold j period at *
      omega
    exact q _ d.2.1 d.2.2 (h.primer d.1)
  rintro rfl
  exact ⟨a,fun _ l _ => h.quiet l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill

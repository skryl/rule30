import Rule30.CopperGuardTimerRun

/-!
The full parsed and reduced schedules agree for every rank.
There are two exact tests with no tape or length argument. One
uses the strobe threshold on the ordinary guarded compiler.
The marked compiler also gives the fixed physical head word.
Neither test removes the need to follow the appointments.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program halted)
open Queue.Flare.Focus.Path (state live)
open GuardSentinel (socket input key)
open GuardBeacon (table line)

variable (p : Program) (w : Word)

theorem outIff : out p w ↔ Halts CTS.next halted (CTS.initial p w) := by
  constructor
  · rintro ⟨k,n,h,e⟩
    have z := (terminalVisit p w h).mp e
    apply Classical.byContradiction
    intro a
    have g : live p w (k+1) := fun i _ f => a ⟨i,f⟩
    exact GuardSentinel.reaches p w _ g k (by have := (GuardBeacon.keyLaw p w (k+1)).1;omega) z
  intro h
  obtain ⟨i,g,e⟩ := GuardSentinel.firstEmpty p w h
  have l := (contact p w _ _).mpr ((GuardBeacon.source p w i _).mpr ⟨g,rfl⟩)
  refine ⟨_,_,l,(terminalVisit p w l).mpr ?_⟩
  change (state (socket p w).prog (input p w) (key p w i)).tape=[]
  rw [GuardSentinel.content,show (state p w i).tape=[] from e]
  rfl

theorem pairIff :
    pair (table p) (line w) ↔ Halts CTS.next halted (CTS.initial p w) :=
  (result _ _).trans (GuardBeacon.exactEvent p w)

theorem nonempty {k n : Nat} (h : appointment p w k=some n)
    (e : stop k n (bit p w k n)=false) :
    ∃ d,jump p w k n=some d ∧ 0<d ∧ appointment p w (k+1)=some (n+d) := by
  have g : ∃ d,jump p w k n=some d := by
    unfold bit at e
    unfold jump command
    simp [e]
  obtain ⟨d,a⟩ := g
  obtain ⟨f,l,m⟩ := onlineVisit p w h a
  exact ⟨d,a,by omega,m⟩

theorem threshold {k n : Nat} (a : appointment p w k=some n) :
    stop k n (bit p w k n)=true ↔
      halted (state (socket p w).prog (input p w) k) := by
  rw [←terminalVisit p w a,jump,command,bit]
  split <;> rename_i y <;> simp [y]

theorem noLater {k n m v : Nat}
    (a : appointment p w k=some n) (e : jump p w k n=none)
    (g : appointment p w (k+m)=some v) : m=0 := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := (terminalVisit p w a).mp e
    have l := (GuardBeacon.authentic p w ((contact p w _ _).mp g)).1
    exact False.elim (l k (by omega) h)

end Rule30.Copper.GuardTimer

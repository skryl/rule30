import Rule30.CompassRingEvent

/-!
At every recognized launch of any three-entry program, the head,
the selected line, and the emptiness output are literal cells. The
complete next moving row satisfies the same invariant.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open CTS (Config initial next)
open Plan (Target)
open HeadPilot (q live)

def rules (p : Target) (i : Nat) := p.prog.rules ⟨i%p.prog.size,Nat.mod_lt _ p.prog.positive⟩
def compile (p : Target) := bank (rules p)

def State {p : Target} (c : Config p.prog) (x : Row) :=
  ∃ j, c.phase.val=j%3 ∧ x=row j c.tape

def code := HeadPilot.install (launch 0)

theorem encoded (w : Pulse.Word) : code.row w=row 0 w := HeadPilot.encoded _ _

theorem init (p : Target) (w : Pulse.Word) :
    State (p:=p) (initial p.prog w) (code.row w) :=
  ⟨0,rfl,encoded _⟩

theorem controls {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) :
    x 2=c.tape.isEmpty ∧ x 142=decide (c.tape.head?=some true) ∧
    x 15=decide (c.tape.head?=some false) ∧
    decode x=c.tape.head?.map (fun b => (c.phase.val,b)) ∧
    (x (line p.mark.val)=true ↔ p.marked c) := by
  obtain ⟨j,z,rfl⟩ := h
  refine ⟨empty ..,(data ..).1,(data ..).2,?_,?_⟩
  · rw [triple,z]
  have u := p.mark.isLt
  rw [arm _ _ (by omega),decide_eq_true_iff,Plan.Target.marked,←z,Fin.ext_iff]

theorem nextPhase {p : Target} (n : p.prog.size=3)
    {i : Fin p.prog.size} {j : Nat} (e : i.val=j%3) :
    (i.val+1)%p.prog.size=(j+1)%3 ∧ rules p (j%3)=p.prog.rules i := by
  refine ⟨?_,?_⟩
  · rw [e,n,Nat.mod_add_mod]
  rw [rules]
  apply congrArg p.prog.rules
  apply Fin.ext
  dsimp only
  rw [←e,Nat.mod_eq_of_lt i.isLt]

theorem nextState {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) {t : Nat} (g : Event (compile p) x t) :
    State (p:=p) (next c) (q.after x t) := by
  obtain ⟨j,z,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at z g ⊢
    cases w with
    | nil =>
      have := (progress g).2
      rw [empty] at this
      contradiction
    | cons b w =>
      obtain ⟨a,v⟩ := nextPhase n z
      refine ⟨j+1,a,?_⟩
      rw [compile] at g
      rw [result g,v]
      cases b <;> simp [next]

theorem step {p : Target} {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) (a : ¬CTS.halted c) : ∃ t, Event (compile p) x t := by
  obtain ⟨j,_,rfl⟩ := h
  cases z : c.tape with
  | nil => exact False.elim (a z)
  | cons b w =>
    obtain ⟨_,g,_⟩ := available (rules p) j b w
    exact ⟨_,g⟩

end Rule30.Rotor.Front.Pair.Compass.Ring

import Rule30.CompassPerchPower
import Rule30.CompassAbacusPulse
import Rule30.DrainUnique

/-!
Both compilers admit the same test on their final phase. At the
actual empty launch the positive read begins at a power of eight.
Checking the raw signals alone, even at exactly the potential
final powers, gives unboundedly many false candidates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open CTS (Program)
open Plan (Target)

def signals (p : Program) (w : Word) (i t : Nat) :=
  let x := (code p).row w
  (¬hit x (begin p w i t) (high p w i) ∧ hit x (begin p w i t) (low p w i)) ∧
    hit x (whenAt p w i t) (ray p w i)

def final (p : Program) (w : Word) (i t : Nat) :=
  Visit p w i t ∧ i%p.size+1=p.size ∧ signals p w i t

def lastOne {p : Program} (c : CTS.Config p) :=
  c.phase.val+1=p.size ∧ c.tape.head?=some true

theorem qualify (p : Program) (w : Word) (i : Nat) :
    lastOne (current p w i) ↔ ∃ t, final p w i t := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨t,h⟩ := arrives p w i (fun z => by rw [z] at v;contradiction)
    rw [(linked h).1,phase] at u
    exact ⟨t,h,u,(openingSignal h).mpr v,(literal h).mpr v⟩
  rintro ⟨t,h,u,v⟩
  refine ⟨?_,(openingSignal h).mp v.1⟩
  rw [(linked h).1,phase,u]

theorem abacus (p : Abacus.Program) (s : Abacus.State) :
    Halts (Abacus.step p) (Abacus.stopped p) s ↔
    ∃ i t, final (Abacus.compile p) (Abacus.input p s) i t :=
  (Abacus.marked p s).trans (exists_congr (qualify _ _))

theorem drain (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ i t, final (Drain.compile p) (Drain.seed p w) i t :=
  (Drain.pulse p w).trans (exists_congr (qualify _ _))

theorem abacusTime {p : Abacus.Program} {s : Abacus.State} {i t : Nat}
    (h : final (Abacus.compile p) (Abacus.input p s) i t) :
    candidate (Abacus.compile p) (Abacus.input p s) i t := by
  have e : Abacus.signal (Abacus.trace p s i) := (qualify _ _ _).mpr ⟨t,h⟩
  have f := Abacus.identify p s i (.inl e)
  apply (honest h.1).mpr
  change (Abacus.walk (Abacus.initial p s) i).tape=[true]
  rw [f.reach]
  rfl

theorem drainTime {p : Target} {w : Word} {i t : Nat}
    (h : final (Drain.compile p) (Drain.seed p w) i t) :
    candidate (Drain.compile p) (Drain.seed p w) i t := by
  have e : (Drain.machine p).high (Drain.trace p w i) := (qualify _ _ _).mpr ⟨t,h⟩
  obtain ⟨k,u,f⟩ := Drain.terminal p w ((drain p w).mpr ⟨i,t,h⟩)
  rcases Nat.lt_trichotomy i k with l|l|l
  · have g := (f.earlier _ l).2.2 e.2
    exact False.elim (Nat.ne_of_lt g e.1)
  · subst k
    apply (honest h.1).mpr
    change (Drain.Machine.path (Drain.initial p w) i).tape=[true]
    rw [f.final]
    rfl
  rw [Drain.after p w k f i l] at e
  exact False.elim (by have := e.2;contradiction)

theorem spurious (p : Program) (w : Word) (N : Nat) :
    ∃ i t, N<i ∧ i%p.size+1=p.size ∧ candidate p w i t ∧ signals p w i t := by
  let i := p.size*(N+w.length+1)+(p.size-1)
  have a : N+w.length+1≤p.size*(N+w.length+1) :=
    Nat.le_mul_of_pos_left _ p.positive
  have h := within p w i (by unfold i;omega)
  refine ⟨i,_,by unfold i;omega,?_,h,pair h,unqualified h⟩
  have := p.positive
  unfold i
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

theorem falsePositive (p : Target) (w : Word)
    (h : ¬Halts CTS.next p.marked (CTS.initial p.prog w)) (N : Nat) :
    let q := Drain.compile p
    let v := Drain.seed p w
    ∃ i t, N<i ∧ i%q.size+1=q.size ∧ candidate q v i t ∧ signals q v i t ∧ ¬Visit q v i t := by
  obtain ⟨i,t,u,d,c,y⟩ := spurious (Drain.compile p) (Drain.seed p w) N
  exact ⟨i,t,u,d,c,y,fun z => h ((drain p w).mpr ⟨i,t,z,d,y⟩)⟩

end Rule30.Rotor.Front.Pair.Compass.Perch

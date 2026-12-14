import Rule30.CompassQueueTrial
import Rule30.Plan.Pass

/-!
The repaired source convention uses the pre-step phase and the
current head, independently of the appendant. A marked one can
be recognized at the first clearance, before the extension search.
An empty tape is always silent.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Plan (Target)
open CTS (Config halted next)

def markedAt (size d mark : Nat) (x : Row) (t : Nat) : Bool :=
  someUpTo t fun j => decide (j/3%size=mark) && (board d x).popAt x j (some true) t

theorem readMark {p : Target} {c : Config p.prog} {x : Row} (h : State c x) :
    p.marked c ↔ ∃ t, 0<t ∧ markedAt p.prog.size (data p.prog).length p.mark.val x t=true := by
  obtain ⟨j,a,rfl⟩ := h
  let q := panel p.prog
  simp only [Target.marked,a,markedAt,(hardware ..).1,anyBound,Bool.and_eq_true,
    decide_eq_true_eq,Panel.readPop]
  constructor
  · rintro ⟨u,v⟩
    have z : j/3%p.prog.size=p.mark.val := congrArg Fin.val u
    cases e : c.tape with
    | nil => rw [e] at v;contradiction
    | cons b w =>
      rw [e,List.head?_cons] at v
      have f := Option.some.inj v
      subst b
      exact ⟨skip j true,positive ..,j,Nat.le_of_lt (q.popBound (q.one j w)),z,q.one j w⟩
  rintro ⟨t,_,i,_,g,f⟩
  have r := q.unique f.1 (q.touched j c.tape)
  subst i
  refine ⟨Fin.ext g,?_⟩
  cases e : c.tape with
  | nil =>
    rw [e] at f
    have := (q.uniquePop f (q.endMark j)).2.1
    contradiction
  | cons b w =>
    rw [e] at f
    exact (q.uniquePop f (q.symbol j b w)).2.1.symm

theorem silent {p : Target} {c : Config p.prog} (h : halted c) (m : Nat) :
    ¬p.marked (iterateSource next c m) := by
  have e : iterateSource next c m=c := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterateSource,show next c=c by rw [next,h],ih]
  rw [e,Target.marked,h]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue

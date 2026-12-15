import Rule30.CompassGrowthCounterCompareInput

/-!
A stationary word for the natural zero result. The word depends
only on D, the chosen pivot depth, and excludes every earlier
tick. Its final one lies at the advancing right edge.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (stamp address)
open Scale.Fresh (single)
open Fast.Timer (fires)

def face (D : Nat) (j : Nat) := Fast.origin ((D+1)/2) (↑j-(D:Int))

def guard (D w : Nat) : Detector :=
  ⟨0,List.ofFn fun i : Fin (w+1) => face D i,by simp⟩

theorem matches_word (D w : Nat) (x : Row) :
    (guard D w).fires x ↔ ∀ j≤w, x (↑(j:Nat))=face D j := by
  constructor
  · intro h j l
    simpa only [guard,List.get_eq_getElem,List.getElem_ofFn,Int.zero_add] using h ⟨j,by simp [guard];omega⟩
  intro h j
  have l : j.val≤w := by have := j.isLt;simp [guard] at this;omega
  simpa only [guard,List.get_eq_getElem,List.getElem_ofFn,Int.zero_add] using h j.val l

theorem last (D : Nat) : face D D=true := by
  rw [face,Int.sub_self]
  exact (Clock.one.after _).1

theorem first (D : Nat) : face D 0=true := by
  let t := (D+1)/2
  change Ruler.frame Rule30.Counter.one t (↑(0:Nat)-↑D)=true
  by_cases e : D=2*t
  · rw [show (↑(0:Nat):Int)-↑D=0-2*↑t by omega]
    exact (single.after t).edge.1
  have f : 0<t ∧ D+1=2*t := by unfold t at *;omega
  rw [Ruler.frame,show (↑(0:Nat):Int)-↑D+↑t=0-↑t+1 by omega]
  exact single.train.second t f.1

variable {k : Nat} {p : Program k} {c : State k} {i loss : Nat} {q : Label k} {m : Nat}

theorem picture (p : Program k) (c : State k) (i : Nat) (z : active p c i=0)
    {r : Int} (h : -↑(extent p c i)≤r) :
    Fast.origin (absolute p c i) r=Fast.origin (endPhase (address p c i)) r := by
  obtain ⟨y,a⟩ := calendar p c i
  rw [z,Nat.add_zero,Nat.add_comm] at a
  rw [a]
  exact repeated _ _ _ h

theorem physical {d t : Nat} (h : t=d+extent p c i)
    (f : Guard.start p c+t=absolute p c i) (r : Nat) :
    run (Guard.seed p c d) t r=Fast.origin (absolute p c i) (↑r-↑(extent p c i)) := by
  rw [Guard.moving,f,show (r:Int)+↑d-↑t=↑r-↑(extent p c i) by omega]

theorem not_early (p : Program k) (c : State k) (d D : Nat)
    {r : Nat} (l : r<d+D) :
    ¬(guard D D).fires (run (Guard.seed p c d) r) := by
  intro g
  have z := (matches_word _ _ _).mp g D (Nat.le_refl _)
  rw [last,Guard.moving,Fast.origin,(Clock.one.after _).2 _ (by omega)] at z
  contradiction

theorem identifies {x : Row} (D w : Nat) (A : Nat) (e : x 0=decide (A=0))
    (a : A=0 → ∀ j : Nat, x j=face D j) :
    (guard D w).fires x ↔ A=0 := by
  rw [matches_word]
  constructor
  · intro h
    have f := h 0 (Nat.zero_le _)
    rw [first,Int.natCast_zero,e,decide_eq_true_iff] at f
    exact f
  exact fun b j _ => a b j

namespace Direct

theorem alignment (v : Direct p c i loss q m) :
    stamp p c i=distance p c i loss q m+extent p c i := by
  have h := traveled p c i v.positive
  rw [distance,displacement,v.timing,←indexed,←v.fixed,extent]
  unfold extent at h
  omega

theorem guard_at (v : Direct p c i loss q m) (w : Nat) :
    (guard (extent p c i) w).fires (run (direct p c i loss q m) (stamp p c i)) ↔
      active p c i=0 := by
  have f := v.command.2.1
  rw [v.timing,fires] at f
  apply identifies _ _ _ (Bool.eq_iff_iff.mpr (by simpa using f))
  intro z j
  rw [direct,physical v.alignment (show Guard.start p c+stamp p c i=absolute p c i from rfl),
    picture p c i z (by omega)]
  rfl

theorem guarded (v : Direct p c i loss q m) :
    let d := guard (extent p c i) (extent p c i)
    let x := direct p c i loss q m
    let t := date p c.pc (Table.total c) i loss q m
    (∀ r<t, ¬d.fires (run x r)) ∧ (d.fires (run x t) ↔ active p c i=0) := by
  dsimp only
  rw [v.timing]
  refine ⟨?_,v.guard_at _⟩
  intro r l
  rw [v.alignment] at l
  exact not_early p c _ _ l

end Direct

theorem Valid.guarded (v : Valid p c i loss) :
    let d := guard (extent p c i) (extent p c i)
    let x := seed p c i loss
    let t := time p c i loss
    (∀ r<t, ¬d.fires (run x r)) ∧ (d.fires (run x t) ↔ active p c i=0) := by
  have f := v.decision.2.2.2.2.1
  rw [fires] at f
  refine ⟨?_,identifies _ _ _ (Bool.eq_iff_iff.mpr (by simpa using f)) ?_⟩
  · intro r l
    rw [←v.between.2.1] at l
    exact not_early p c _ _ l
  intro z j
  rw [v.after (by omega : 0≤(j:Int)),post,picture p c i z (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare

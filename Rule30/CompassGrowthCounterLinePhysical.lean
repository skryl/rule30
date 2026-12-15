import Rule30.CompassGrowthCounterLineLatch

/-!
Source status at the actual bus wire, before and after every gate.
The literal pair at a phase depends on one register threshold and
the two fixed exit settings, even after a previous exit was taken.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money)

def row := record (stream p m) (limit k m) true
def wire (t : Nat) := read (stream p m) (limit k m) true t

theorem gate {t : Nat} (l : t<limit k m) :
    let z := run (row p m) t
    let j := site (limit k m) t
    z (j-2)=hit p m t ∧ z (j-1)=hit p m t ∧
      z j=wire p m t ∧ step z (j-1)=wire p m (t+1) ∧
      wire p m (t+1)=(wire p m t && !(hit p m t)) := by
  obtain ⟨a,d,e⟩ := Line.gate (stream p m) _ true l
  refine ⟨a,d,rfl,?_,?_⟩
  · change step (run (row p m) t) _=step (run (row p m) t) (site _ (t+1))
    rw [show site (limit k m) (t+1)=site (limit k m) t-1 by unfold site;omega]
  rw [wire,e]
  change localRule (hit p m t) (hit p m t) (wire p m t)=_
  cases wire p m t <;> cases hit p m t <;> rfl

theorem observed {t : Nat} (l : t≤limit k m) :
    wire p m t=false ↔ (state p m t).pc=none := by
  induction t with
  | zero =>
    change read _ _ true 0=false ↔ (some (slot k 0):PC k)=none
    rw [Line.zero]
    simp
  | succ t ih =>
    rw [(gate p m l).2.2.2.2,failure,←ih (by omega)]
    cases wire p m t <;> cases hit p m t <;> decide

theorem reached {t : Nat} (l : t<limit k m) (a : wire p m t=true) :
    state p m t=candidate p m t ∧
      (step (run (row p m) t) (site (limit k m) t-1)=false ↔
        Two.stopped (machine p) (Two.step (machine p) (state p m t))) := by
  have g := (not_congr (observed p m (Nat.le_of_lt l))).mp (by rw [a];decide)
  rw [(gate p m l).2.2.2.1,observed p m l,←successor,stopped]
  exact ⟨survives p m t g,Iff.rfl⟩

theorem equivalent :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start k m) ↔
      detector.eventually (row p m) := by
  rw [complete,row,closed]
  exact (observed p m (Nat.le_refl _)).symm

theorem alarm (h : Halts (Two.step (machine p)) (Two.stopped (machine p)) (start k m)) :
    detector.fires (run (row p m) (209*limit k m+26)) ∧
      ∀ t<209*limit k m+26, ¬detector.fires (run (row p m) t) :=
  timingAt _ _ _ ((observed p m (Nat.le_refl _)).mpr ((complete p m).mp h))

theorem suffix (t n : Nat) (v : Bool) :
    eval (commands (stream p m) t n) v=false ↔
      v=false ∨ ∃ i,t≤i ∧ i<t+n ∧ hit p m i=true := by
  induction n generalizing t v with
  | zero =>
    rw [commands,eval]
    exact ⟨Or.inl,by rintro (g|⟨i,a,d,_⟩);exact g;omega⟩
  | succ n ih =>
    have r : (stream p m t).apply v=false ↔ v=false ∨ hit p m t=true := by
      change localRule (hit p m t) (hit p m t) v=false ↔ _
      cases hit p m t <;> cases v <;> decide
    rw [commands,eval,ih,r]
    constructor
    · rintro ((a|a)|⟨i,g,d,e⟩)
      · exact .inl a
      · exact .inr ⟨t,by omega,by omega,a⟩
      exact .inr ⟨i,by omega,by omega,e⟩
    rintro (a|⟨i,g,d,e⟩)
    · exact .inl (.inl a)
    by_cases f : i=t
    · exact .inl (.inr (by rw [←f];exact e))
    exact .inr ⟨i,by omega,by omega,e⟩

theorem alternative {t : Nat} (l : t≤limit k m) (v : Bool) :
    let u := Growth.replace (run (row p m) t) (site (limit k m) t) v
    detector.eventually u ↔ v=false ∨ ∃ i,t≤i ∧ i<limit k m ∧ hit p m i=true := by
  dsimp only
  rw [row,(Line.intervene _ _ _ l v).2.2,suffix,Nat.add_sub_of_le l]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch

import Rule30.QuickMixerEnd

/-!
Every finite list of instructions can be supplied in the initial
left half. After the last instruction the two detectors stay silent
at every tick, including during the return to the ordinary driver.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (Rail)

structure Finite (p : List Op) (z : Row) : Prop where
  startup : ∀ b t, t<30 → ¬ (mark b).fires (run z t)
  active : ∀ k (l : k<p.length), Tick p[k] (run z (epoch k))
  done : ∀ b t, epoch p.length≤t → ¬ (mark b).fires (run z t)

theorem traversed {p : List Op} {u : Row} (h : Ready (tape p) u)
    (k : Nat) (l : k≤p.length) : Ready (tape (p.drop k)) (run u (54*k)) := by
  induction k generalizing p u with
  | zero => simpa [Rule30.run] using h
  | succ k ih =>
    cases p with
    | nil => simp at l
    | cons o p =>
      have q : Ready (tape p) (run u 54) := (instruction (o:=o) h).2
      rw [show 54*(k+1)=54+54*k by omega,run_add,List.drop_succ_cons]
      exact ih q (by simp at l;omega)

theorem finite (p : List Op) {v : Bool} {x : Nat} (g : Lifetime.InBox x (Sampler.rear v 0)) :
    Finite p (setUp (tape p) x) := by
  have s := start (tape p) g
  refine ⟨s.1,?_,?_⟩
  · intro k l
    have a := traversed s.2.2.2 k (by omega)
    rw [List.drop_eq_getElem_cons l,tape] at a
    rw [epoch,run_add]
    exact (instruction a).1
  intro b t h
  have a := traversed s.2.2.2 p.length (by omega)
  rw [List.drop_length] at a
  rw [show t=epoch p.length+(t-epoch p.length) by omega,run_add,epoch,run_add]
  exact stopped a b _

variable {p : List Op} {z : Row}

theorem Finite.update (h : Finite p z) (k : Nat) (l : k<p.length) :
    value z (k+1)=p[k].update (value z k) (fresh z k) := by
  rw [value,successor,run_add,value,fresh,run_add z _ 19]
  exact (h.active k l).update

theorem Finite.pulse (h : Finite p z) (b : Bool) (k t : Nat) (l : k<p.length) (e : t<54) :
    (mark b).fires (run z (epoch k+t)) ↔ p[k]=.emit ∧ value z k=b ∧ t=delay b := by
  rw [run_add]
  exact (h.active k l).outputs b t e

theorem Finite.exact (h : Finite p z) (b : Bool) (t : Nat) :
    (mark b).fires (run z t) ↔
    ∃ k, ∃ l : k<p.length, p[k]=.emit ∧ value z k=b ∧ t=epoch k+delay b := by
  constructor
  · intro y
    have l : 30≤t := Nat.le_of_not_lt (fun a => h.startup b t a y)
    have g : t<epoch p.length := Nat.lt_of_not_le (fun a => h.done b t a y)
    let k := (t-30)/54
    let d := (t-30)%54
    have e : t=epoch k+d := by unfold epoch k d;omega
    have j : k<p.length := by unfold epoch at g;unfold k;omega
    rw [e] at y
    obtain ⟨a,c,f⟩ := (h.pulse b k d j (by unfold d;omega)).mp y
    exact ⟨k,j,a,c,by omega⟩
  rintro ⟨k,l,a,c,rfl⟩
  exact (h.pulse b k _ l (by cases b <;> decide)).mpr ⟨a,c,rfl⟩

end Rule30.Quick.Seven.Mixer

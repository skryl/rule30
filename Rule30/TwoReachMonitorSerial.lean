import Rule30.TwoReachMonitorDense

/-!
On the separated physical tape an effective geometric bound suffices
for an effective command-tail bound. The common left background may
itself encode an arbitrary nonperiodic protocol. First expand all
idle rotations into the dense clock without changing any row cell.
-/
namespace Rule30.Two.Reach.Monitor
open Feedback.Five
open Feedback.Five.Serial (Input words program position)
open Barrington.Edits (same)
variable {α : Type}

def expand (f : Input) : Input := fun k => (program f (k+1))[k]?.getD false

theorem within (f : Input) {k n : Nat} (h : k<position n) :
    expand f k=(program f n)[k]?.getD false := by
  unfold expand
  rcases Nat.le_total (k+1) n with l|l
  · obtain ⟨u,e⟩ := Serial.longer f l
    rw [e,List.getElem?_append_left (by rw [Serial.length];have := Serial.enough (k+1);omega)]
  obtain ⟨u,e⟩ := Serial.longer f l
  rw [e,List.getElem?_append_left (by rw [Serial.length];exact h)]

theorem expanded (f : Input) (n : Nat) :
    words (expand f) (position n)=program f n := by
  unfold words
  apply List.ext_getElem (by rw [List.length_map,List.length_range,Serial.length])
  intro k h g
  rw [List.length_map,List.length_range] at h
  rw [List.getElem_map,List.getElem_range,within f h,List.getElem?_eq_getElem g]
  rfl

theorem unchanged (f : Input) (s : State) :
    First.Dense.row (expand f) s=Serial.start f s := by
  funext i
  rw [First.Dense.row,Serial.start]
  split
  next h =>
    let n := (-i).toNat
    have l := Serial.enough n
    rw [First.Dense.initial (expand f) (position n) Dwell.profile i (by unfold n at *;omega) h,
      Serial.initial f n Dwell.profile i (by unfold n at *;omega) h,expanded]
  rfl

theorem shared {f g : Input} {n : Nat} (h : same f g n) :
    same (expand f) (expand g) (position n) := by
  have tail (r : Nat) (l : n≤r) : ∃ u, program f r=program f n++u ∧
      program g r=program g n++u := by
    induction r with
    | zero => rw [show n=0 by omega];exact ⟨[],by simp⟩
    | succ r ih =>
      by_cases b : n=r+1
      · rw [b];exact ⟨[],by simp⟩
      obtain ⟨u,e,d⟩ := ih (by omega)
      exact ⟨u++Serial.segment (position r) (g r),by
        rw [program,program,e,d,h r (by omega),List.append_assoc,List.append_assoc]
        exact ⟨rfl,rfl⟩⟩
  intro k l
  have v := Serial.enough n
  obtain ⟨u,e,d⟩ := tail (k+1) (by omega)
  rw [expand,expand,e,d,List.getElem?_append_right (by rw [Serial.length];exact l),
    List.getElem?_append_right (by rw [Serial.length];exact l),Serial.length,Serial.length]

structure Separated (α : Type) where
  input : α → Input
  seed : α → State
  radius : α → Nat
  outside : ∀ x y i, i < -↑(radius x) → i < -↑(radius y) →
    Serial.start (input x) (seed x) i=Serial.start (input y) (seed y) i

namespace Separated
variable (l : Separated α)

def row (x : α) := Serial.start (l.input x) (l.seed x)

def tape : Tape α where
  input x := expand (l.input x)
  seed := l.seed
  cutoff x := position (l.radius x)
  tail x y k u v := by
    have h : same (l.input x) (l.input y) (max (l.radius x) (l.radius y)) :=
      Barrington.Edits.finite (s:=l.seed x) (r:=l.seed y)
        (fun i _ => l.outside x y i (by omega) (by omega))
    apply shared h k
    rcases Nat.le_total (l.radius x) (l.radius y) with b|b
    · rw [Nat.max_eq_right b];exact v
    rw [Nat.max_eq_left b];exact u

theorem physical (x : α) : l.tape.row x=l.row x := unchanged _ _

theorem decision (probe : Nat → Row → Bool) :
    ∃ (u : List α) (a : ((l.tape.orbit probe).monitor (Orbit.full _)).Advice u),
      u.length≤5 ∧ ∀ x, Device.answer a x=true ↔ ∃ k, probe k (view (l.row x) k)=true := by
  obtain ⟨u,a,v,g⟩ := l.tape.decision probe
  exact ⟨u,a,v,fun x => by rw [← l.physical];exact g x⟩

end Separated
end Rule30.Two.Reach.Monitor

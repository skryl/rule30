import Rule30.DoubleTapeProbeCoupling

/-! An actual one-cell intervention on the natural coupling path.
Pick the last open gate. A flip immediately above the target
changes it one tick later and on every tick through the return. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

/-- The sole edit is on ray j+1 at tick u, site j+1+u. -/
def edit (x : Row) (j : Int) (u t : Nat) :=
  frame (flip (frame x u) (j+1)) (t-u)

structure Path (x : Row) (j : Int) (u t : Nat) : Prop where
  early : u<t
  gate : frame x u (j+2)=false
  later : ∀ s, u<s → s<t → frame x s (j+2)=true

variable {x y : Row} {j : Int} {u t k a n : Nat}

theorem edit.front (x : Row) (j : Int) (le : u≤t) :
    Rightmost (edit x j u t) (frame x t) (j+1) := by
  have f : Rightmost (flip (frame x u) (j+1)) (frame x u) (j+1) :=
    ⟨(flip.single ..).mpr rfl,fun _ hi => if_neg (by omega)⟩
  have g := Ruler.front f (t-u)
  rwa [←Ruler.add x,Nat.add_sub_of_le le] at g

private theorem lastGate (e : x j=y j) (d : frame x t j≠frame y t j) :
    (∃ u, Path x j u t) ∨ (∃ u, Path y j u t) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin] at d;contradiction
  | succ t ih =>
    by_cases q : frame x t (j+2)=false
    · exact Or.inl ⟨t,by omega,q,fun _ _ _ => by omega⟩
    by_cases r : frame y t (j+2)=false
    · exact Or.inr ⟨t,by omega,r,fun _ _ _ => by omega⟩
    have q' := (show ∀ v : Bool, v≠false → v=true by decide) _ q
    have r' := (show ∀ v : Bool, v≠false → v=true by decide) _ r
    rw [Ruler.add,Ruler.add y,Rotor.tick,Rotor.tick,q',r',Bool.or_true,Bool.or_true] at d
    rcases ih (fun eq => d (by rw [eq])) with ⟨u,v⟩|⟨u,v⟩
    · refine Or.inl ⟨u,by have := v.early;omega,v.gate,?_⟩
      intro s lt hi
      by_cases z : s=t
      · exact z.symm ▸ q'
      exact v.later _ lt (by omega)
    refine Or.inr ⟨u,by have := v.early;omega,v.gate,?_⟩
    intro s lt hi
    by_cases z : s=t
    · exact z.symm ▸ r'
    exact v.later _ lt (by omega)

theorem Path.holds (p : Path x j u t) (s : Nat) (lt : u<s) (le : s≤t) :
    edit x j u s j= !frame x s j := by
  induction s with
  | zero => omega
  | succ s ih =>
    have l : u≤s := by omega
    have g := edit.front x j l
    have next : edit x j u (s+1)=frame (edit x j u s) 1 := by
      rw [edit,edit,show s+1-u=s-u+1 by omega,Ruler.add]
    rw [next,Ruler.add,Rotor.tick,Rotor.tick,g.2 (j+2) (by omega)]
    by_cases z : u=s
    · subst s
      rw [p.gate,Bool.or_false,Bool.or_false,
        show edit x j u u j=frame x u j by
          rw [edit,Nat.sub_self,Ruler.origin,flip,if_neg (by omega)]]
      have a := g.1
      exact (show ∀ a b c : Bool, b≠c → (a ^^ b)= !(a ^^ c) by decide) _ _ _ a
    rw [p.later s (by omega) (by omega),Bool.or_true,Bool.or_true,ih (by omega) (by omega)]
    cases frame x s j <;> decide

theorem Path.returned (p : Path x j u t) :
    Rightmost (edit x j u t) (frame x t) (j+1) ∧
      edit x j u t j= !frame x t j :=
  ⟨edit.front x j (Nat.le_of_lt p.early),p.holds _ p.early (Nat.le_refl _)⟩

theorem Coupled.path (h : Coupled x y k) :
    (∃ u, Path x (tap (k+1)) u 64640) ∨
    (∃ u, Path y (tap (k+1)) u 64640) :=
  lastGate h.equal h.split

/-- One or both of the visits in the unedited pair have a one-site
switch affecting the next value of the deeper tap. -/
theorem Live.path (h : Live x a n) (le : 4*radix k≤n) :
    ∃ i<4*radix k, ∃ u, Path (frame x (duration i)) (tap (k+1)) u 64640 := by
  obtain ⟨i,lt,j,w,_,c⟩ := h.coupled le
  rcases c.path with q|q
  · exact ⟨i,by omega,q⟩
  exact ⟨j,by omega,q⟩

/-- When the affected input is a helper (a gap of two or more),
all lower-value digits persist and the decoded higher bit flips. -/
theorem Path.helper (p : Path x (tap (k+1)) u 64640)
    (gap : tap (k+1)+1<tap k) :
    let z := edit x (tap (k+1)) u 64640
    read z (k+1)=read (frame x 64640) (k+1) ∧
    digit z (k+1)= !digit (frame x 64640) (k+1) := by
  have eq := read.same (k:=k) (fun j lo => p.returned.1.2 j (by omega))
  refine ⟨eq,?_⟩
  dsimp only
  rw [digit,digit,raw,raw,eq,p.returned.2]
  exact (show ∀ v w : Bool, (!v ^^ w)= !(v ^^ w) by decide) _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter

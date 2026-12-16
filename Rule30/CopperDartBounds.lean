import Rule30.CopperDartVeto

/-! The receiver is far enough downstream to report strictly after the first
empty command. The complete moving parse persists through exhaustion. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
open Queue.Binary (parse Move)
variable (sync : Bool) (n : Nat) (a b : Bool)

theorem terminal (h : active a b) :
    ∃ j, live program (input n a b) j ∧ CTS.halted (current n a b j) := by
  by_cases e : ∃ j, live program (input n a b) j ∧ CTS.halted (current n a b j)
  · exact e
  have u (k : Nat) : live program (input n a b) k := by
    induction k with
    | zero => intro j s;omega
    | succ k ih =>
      intro j s l
      rcases Nat.eq_or_lt_of_le (show j≤k by omega) with m|m
      · subst j;exact e ⟨k,ih,l⟩
      exact ih j m l
  refine ⟨stop n+extraSteps a b,u _,?_⟩
  rw [Fuse.empty _ _ _ h];rfl

theorem parseAt (j : Nat) (l : live program (input n a b) j) :
    let c := sender sync n a b
    let t := strobe n a b j
    let s := current n a b j
    Queue.Binary.State c s t ∧
      parse c 18 (c.row t) j s.tape=true ∧
      ((∃d,Move c Flag.shape (c.row t) d) ↔ ¬CTS.halted s) := by
  let c := sender sync n a b
  obtain ⟨f,u,v⟩ := Queue.Binary.reaches (c:=c) rfl l
  have z : Queue.Binary.State c (current n a b j) (strobe n a b j) := ⟨j,f,u,v⟩
  rw [show (Queue.Fast.raw program).length=18 by decide] at v
  have q := (Queue.Binary.transition c (table sync n a b) z).1
  rw [show Queue.Fast.shape program=Flag.shape by decide] at q
  exact ⟨z,(Queue.Binary.parsed c u v ..).mpr ⟨rfl,rfl⟩,q⟩

theorem timeZero : time sync n a b 0=0 := by
  simp [time,Fuse.strobe,Queue.Binary.elapsed,state,iterateSource,CTS.initial]

theorem rising (i j : Nat) (l : i<j) (u : live program (input n a b) j) :
    time sync n a b i<time sync n a b j :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (table sync n a b) rfl u l)
    (by have := minimum sync n b;omega)

theorem budget (i : Nat) (l : live program (input n a b) i)
    (m : CTS.halted (current n a b i)) : time sync n a b i<links sync n := by
  have e := (Fuse.outcome n a b).1.mp ⟨i,m⟩
  have ij : i≤stop n+extraSteps a b := by
    apply Nat.le_of_not_lt
    intro u
    apply l _ u
    change CTS.halted (current n a b _)
    rw [Fuse.empty _ _ _ e];rfl
  have y : i≤stop n+184 := by
    have z : extraSteps a b≤184 := by cases a <;> cases b <;> decide
    omega
  have f : strobe n a b i≤limit n := by
    rw [Fuse.strobe,Queue.Binary.elapsed]
    rw [show (state program (input n a b) i).tape=[] from m]
    exact Nat.le_trans (Nat.sub_le ..)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) y))
  have a' : stride sync n b≤stride sync n false+stride sync n true := by cases b <;> omega
  have v := Nat.mul_le_mul a' f
  unfold links time;omega

theorem timely (i : Nat) (l : live program (input n a b) i) (e : active a b) :
    time sync n a b i<date sync n a b := by
  obtain ⟨j,v,z⟩ := terminal n a b e
  have u : i≤j := Nat.le_of_not_lt (fun r => l _ r z)
  have d : time sync n a b j<links sync n := budget sync n a b j v z
  have w : time sync n a b i≤time sync n a b j := by
    rcases Nat.eq_or_lt_of_le u with rfl|f
    · exact Nat.le_refl _
    exact Nat.le_of_lt (rising sync n a b _ _ f v)
  unfold date Socket.alarm
  have f : (layout sync n b).links=links sync n := rfl
  omega

end Rule30.Copper.Dart

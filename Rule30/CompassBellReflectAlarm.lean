import Rule30.CompassBellReflectTally
import Rule30.CompassBellApertureCompare

/-!
A fixed alarm compares two independent lengths. The common waiting
margin is optional for deciding whether a mark occurs. Taking a
length-only margin leaves time for a direct two-tick simulation of
each tag command up to the first mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

open Watched (alarm)
open Watched.Control (First probe encoding)
open Watched.Control.Twelve

def counts (w : Bits) := tally (extract w)

def code (slack : Nat → Nat) : Encoding :=
  let a := fun w => Physical.depth (slack w.length) (counts w).1
  let b := fun w => Physical.depth (slack w.length) (counts w).2
  encoding (fun w => Cargo.instructions (b w) probe)
    (fun w => pack (a w+2) (Physical.payload false false))

theorem installed (slack : Nat → Nat) (w : Bits) :
    (code slack).row w =
      Physical.row (slack w.length) (counts w).1 (counts w).2 false false := by
  let a := fun w => Physical.depth (slack w.length) (counts w).1
  let b := fun w => Physical.depth (slack w.length) (counts w).2
  exact Cargo.fixed_program a b (fun _ => Physical.payload false false) (fun _ => []) w

theorem physical (slack : Nat → Nat) {w : Bits} (h : Shape w) :
    Reaches (start w) ↔ alarm.eventually ((code slack).row w) := by
  rw [installed,unequal h]
  have t := Physical.exact (slack w.length) (counts w).1 (counts w).2 false false
  change (counts w).1≠(counts w).2 ↔ _
  dsimp only at t
  split at t
  · exact iff_of_true (by omega) ⟨_,t.1⟩
  split at t
  · exact iff_of_true (by omega) ⟨_,t.1⟩
  exact iff_of_false (by omega) (by simpa using t)

theorem limit {w : Bits} (h : Shape w) : 2*(extract w).length ≤ w.length := by
  have e (b c d : Bool) : (send b c d).length≤3 := by
    cases b <;> cases c <;> cases d <;> decide
  induction h with
  | last a b c d =>
    rw [extract,show extract []=[] from rfl,List.append_nil]
    have := e b c d
    change _ ≤ 6
    omega
  | more a b c d _ ih =>
    simp only [extract,List.length_append,List.length_cons]
    have := e b c d
    omega

def levels (n : Nat) := (n/2+1).log2+1
def budget (n : Nat) := n + levels n * (3*(n/2+1))
def margin (n : Nat) := budget n/30

theorem bounded {w : Bits} (h : Shape w) (e : Reaches (start w)) :
    ∃ k, FirstMark (start w) k ∧ w.length≤k ∧ k<budget w.length := by
  have l := limit h
  have r := bound (extract w)
  have b : (rank (extract w)).natAbs<2^(levels w.length) :=
    Nat.lt_of_le_of_lt (by omega : _ ≤ w.length/2+1) Nat.lt_log2_self
  obtain ⟨k,t,u⟩ := sooner (extract w) _ b ((verdict h).mp e)
  refine ⟨_,(generated h).transfer t,by omega,Nat.add_lt_add_left ?_ _⟩
  exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (by rw [size];omega))

theorem prior (w : Bits) (t : Nat) (l : t<2*budget w.length) :
    ¬alarm.fires (run ((code margin).row w) t) := by
  have f := Physical.exact (margin w.length) (counts w).1 (counts w).2 false false
  rw [installed]
  dsimp only at f
  split at f
  · exact f.2 t (by unfold Physical.depth margin;omega)
  split at f
  · exact f.2 t (by unfold Physical.depth margin;omega)
  have e : ¬alarm.eventually (Physical.row (margin w.length)
      (counts w).1 (counts w).2 false false) := by simpa using f
  exact fun u => e ⟨t,u⟩

theorem through {w : Bits} (h : Shape w) {i : Nat}
    (q : ∀ j<i, ¬Mark (At (start w) j)) (t : Nat) (l : t<2*i) :
    ¬alarm.fires (run ((code margin).row w) t) := by
  intro a
  obtain ⟨k,p,_,e⟩ := bounded h ((physical margin h).mpr ⟨t,a⟩)
  have y := Nat.le_of_not_gt (fun z => q k z p.1)
  exact prior w t (by omega) a

theorem nextStep (c : State) (j : Nat) : At c (j+1)=CTS.next (At c j) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => exact ih _

def sim : Simulation (@CTS.next Digits.program) Mark alarm where
  Rel c x := ∃ w i, Shape w ∧ c=At (start w) i ∧ x=run ((code margin).row w) (2*i) ∧
    ∀ j<i, ¬Mark (At (start w) j)
  finish := by
    rintro _ _ ⟨w,i,h,rfl,rfl,q⟩ e
    obtain ⟨t,b⟩ := (physical margin h).mp ⟨i,e⟩
    have z := Nat.le_of_not_gt (fun l => through h q t l b)
    exact ⟨t-2*i,by rw [←run_add,Nat.add_sub_of_le z];exact b⟩
  advance := by
    rintro _ _ ⟨w,i,h,rfl,rfl,q⟩ a
    have p : ∀ j<i+1, ¬Mark (At (start w) j) := by
      intro j u
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with b|rfl
      · exact q _ b
      exact a
    refine ⟨2,by decide,⟨w,i+1,h,(nextStep _ _).symm,?_,p⟩,?_⟩
    · rw [←run_add,Nat.mul_succ]
    intro j t
    rw [←run_add]
    exact through h p _ (by omega)

theorem initialized {w : Bits} (h : Shape w) : sim.Rel (start w) ((code margin).row w) :=
  ⟨w,0,h,rfl,rfl,by intro j l;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

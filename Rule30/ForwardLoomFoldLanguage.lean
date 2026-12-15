import Rule30.ForwardLoomFoldSource
import Rule30.CompassBellCrestGridSeparate

/-! Each size n = 4^k admits a full comparison table of k+1
independent choices on both axes. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid (tableCount)
open Cadence (Flags writes pad)

def sample (n b : Nat) : Flags :=
  List.replicate (active n b) (false,true,true)++List.replicate (2*n) (false,false,false)

theorem canonical {n b : Nat} (u : 0<b) (h : b≤n) : Valid n b (sample n b) := by
  refine ⟨u,h,?_,?_,?_⟩
  · simp only [sample,List.length_append,List.length_replicate,active,count];omega
  · have a (x y : Nat) : writes (List.replicate x (false,true,true)++
        List.replicate y (false,false,false))=x := by
      induction x with
      | zero =>
        rw [List.replicate_zero,List.nil_append]
        induction y with
        | zero => rfl
        | succ y ih => rw [List.replicate_succ,writes,ih];rfl
      | succ x ih => rw [List.replicate_succ,List.cons_append,writes,ih,Nat.add_comm];rfl
    exact a _ _
  intro p l
  rcases List.mem_append.mp l with v|v
  · rw [(List.mem_replicate.mp v).2];decide
  rw [(List.mem_replicate.mp v).2];decide

def stepSize (k : Nat) := 2^(2*k)

theorem table {k i j : Nat} (h : i≤k) (l : j≤k) :
    let n := stepSize k
    let b := stepSize i
    let c := stepSize j
    Valid n b (sample n b) ∧ legal n b c ∧ (b≤c ↔ i≤j) := by
  have inc {i j : Nat} (a : i≤j) : stepSize i≤stepSize j :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have dec {i j : Nat} (a : i<j) : 3*stepSize i<stepSize j := by
    have t := inc (show i+1≤j from a)
    rw [stepSize,show 2*(i+1)=2+2*i by omega,Nat.pow_add,show 2^2=4 from rfl] at t
    have : 0<stepSize i := Nat.two_pow_pos _
    unfold stepSize at *;omega
  refine ⟨canonical (Nat.two_pow_pos _) (inc h),?_,?_⟩
  · obtain b|b : i≤j ∨ j<i := by omega
    · exact .inl ⟨inc b,⟨_,rfl⟩,Nat.pow_dvd_pow 2 (by omega)⟩
    exact .inr (dec b)
  constructor
  · intro a
    apply Nat.le_of_not_gt;intro z
    have := dec (show j<i by omega);omega
  exact inc

theorem nonregular (cut : Nat) {L : Word → Prop}
    (labels : ∀n,cut≤n → ∀b c s,Valid n b s → legal n b c → (L (input n b c s) ↔ b≤c)) :
    ¬regular L := by
  rintro ⟨S,⟨z⟩,x,step,flag,r⟩
  obtain ⟨f⟩ := tableCount z x
  let k := f.size+cut
  let n := stepSize k
  have large : cut≤n := Nat.le_trans (by unfold k;omega : cut≤2*k)
    (Nat.le_of_lt (Nat.lt_two_pow_self))
  let effect (j : Nat) (a : S) := (core n (stepSize j)).foldl step a
  have split (j i : Nat) (l : i<f.size+1) (b : j<i) (e : effect j=effect i) : False := by
    let m := stepSize i
    have h (d : Nat) (a : d≤k) : L (input n m (stepSize d) (sample n m)) ↔ i≤d := by
      obtain ⟨u,v,w⟩ := table (by unfold k;omega : i≤k) a
      exact (labels _ large _ _ _ u v).trans w
    have p := (r _).mpr ((h i (by unfold k;omega)).mpr (Nat.le_refl _))
    have g : (input n m (stepSize j) (sample n m)).foldl step x=
        (input n m (stepSize i) (sample n m)).foldl step x := by
      simp only [input,tail,List.foldl_append]
      exact congrArg (fun y => (endRun m).foldl step y)
        (congrFun e ((pad (sample n m)).foldl step x))
    rw [←g] at p
    exact Nat.not_le_of_gt b ((h j (by unfold k;omega)).mp ((r _).mp p))
  suffices f.size+1≤f.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => f.index (effect i))
    _ _ (fun _ _ => f.below _)
  intro i j a b h
  have e := f.distinct _ _ h
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (split _ _ b l e)
  · exact l
  exact False.elim (split _ _ a l e.symm)

theorem hard : ¬regular Spark.Source.stops :=
  nonregular 0 (fun n _ _ _ _ h l => classification n h l)

end Rule30.ForwardLoom.Fold

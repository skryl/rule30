import Rule30.ForwardLoomSpoolBill

/-! Even among raw tapes of a single fixed Hamming weight at
each size, the two operands have no regular separator. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid (tableCount)
open Fold (core endRun stepSize)
open Spark.Source (group)

theorem fixedWeight (cut : Nat) {L : Word → Prop}
    (labels : ∀n,cut≤n → ∀b c s,Valid n b n s → Fold.legal n b c →
      weight (input n b c n s)=25*n → (L (input n b c n s) ↔ b≤c)) :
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
    have h (d : Nat) (a : d≤k) : L (input n m (stepSize d) n (sample n m n)) ↔ i≤d := by
      obtain ⟨u,v,w⟩ := Fold.table (by unfold k;omega : i≤k) a
      have q := Nat.lt_of_lt_of_le u.pos u.le
      have g := canonical u.pos u.le (by omega) (Nat.le_refl _)
      have e := g.measured (g.bound v)
      exact (labels _ large _ _ _ g v (by rw [e];omega)).trans w
    have p := (r _).mpr ((h i (by unfold k;omega)).mpr (Nat.le_refl _))
    have g : (input n m (stepSize j) n (sample n m n)).foldl step x=
        (input n m (stepSize i) n (sample n m n)).foldl step x := by
      simp only [input,remain,Fold.tail,List.foldl_append]
      exact congrArg (fun y => (group false (births n n)).foldl step ((endRun m).foldl step y))
        (congrFun e ((pack (sample n m n)).foldl step x))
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

theorem nonregular (cut : Nat) {L : Word → Prop}
    (labels : ∀n,cut≤n → ∀b c z s,Valid n b z s → Fold.legal n b c → (L (input n b c z s) ↔ b≤c)) :
    ¬regular L :=
  fixedWeight cut (fun n h b c s g l _ => labels n h b c n s g l)

theorem hard : ¬regular Spark.Source.stops :=
  nonregular 0 (fun _ _ _ _ _ _ h l => classification h l)

end Rule30.ForwardLoom.Spool

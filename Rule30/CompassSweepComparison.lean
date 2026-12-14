import Rule30.CompassSweepFork

/-!
Both inputs use the same address trace and the same physical dates
through the first write and every intervening command. They differ
at the later read. The changed input reverses the marked output
and produces the same decision there as the one-cell comparison.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state)
open Ruler (frame)
variable (q : Panel)

theorem synced {n k : Nat} (h : target (twin n k)=target n) (v : target n≤k+1) :
    path (twin n k)=path n ∧ q.time (twin n k)=q.time n ∧ q.mark (twin n k)=q.mark n := by
  have t := (q.written (twin n k)).1
  have a : q.offset (twin n k) (target n)=q.offset n (target n) := by
    rw [offset,offset,prefixSame n (by omega)]
  rw [h,a,←(q.written n).1] at t
  exact ⟨by rw [path,path,h,prefixSame n (by omega)],t,by rw [mark,mark,h,a]⟩

theorem compare {n k : Nat} (h : crest n k) :
    step (twin n k)=twin (step n) k ∧
      (∀ t, q.trace (q.row (twin n k)) t=q.trace (q.row n) t) ∧
      q.time (twin n k)=q.time n ∧ q.mark (twin n k)=q.mark n ∧
      q.value n=true ∧ q.value (twin n k)=false := by
  have e : target (twin n k)=target n := (both h).trans h.2.symm
  obtain ⟨a,b,c⟩ := q.synced e (Nat.le_of_eq h.2)
  have f := (operands (fall h).2.2).1
  refine ⟨paired e,fun t => by rw [q.exactTrace,q.exactTrace,b,a],b,c,?_,?_⟩
  · rw [(q.marked n).2.2.2.1,h.2,f]
  rw [(q.marked _).2.2.2.1,both h,paired e,records,f];simp

theorem together {n k m : Nat} (h : crest n k) (w : wait (step n) k m) {i : Nat} (p : i≤m) :
    label (step (twin n k)) i=twin (label (step n) i) k ∧
      q.elapsed (step (twin n k)) i=q.elapsed (step n) i := by
  induction i with
  | zero =>
    refine ⟨(q.compare h).1,?_⟩
    simp [elapsed,base]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have t := w.2.1 i (by omega)
    have e := kept t
    rw [succ,succ,q.more,q.more,a,b,paired e,(q.synced e (by omega)).2.1]
    exact ⟨rfl,rfl⟩

theorem chooseOther {n k m : Nat} (h : crest n k) (w : wait (step n) k m) :
    let x := label (step n) m
    let y := label (step (twin n k)) m
    let r := q.atStage y k
    y=twin x k ∧ q.offset y k=q.offset x k ∧
      q.read r k=q.value (twin n k) ∧ q.latch r k=false ∧ q.test r k=true ∧
      path y=path x ++ [k+3] ∧ target x=k ∧ target y=k+3 ∧
      q.elapsed (step n) (m+1)+q.last k<q.elapsed (step (twin n k)) (m+1) := by
  obtain ⟨a,b⟩ := q.together h w (Nat.le_refl _)
  have g := w.1 m (Nat.le_refl _)
  have c := separates g w.2.2
  have e := (q.compare h).2.2.2.2.2
  have v : k ∈ path (twin (label (step n) m) k) :=
    (addresses ..).mpr ⟨by omega,by rw [away (by omega),g.2.2]⟩
  obtain ⟨u,d,_⟩ := q.raw v
  have t := (q.tested v).2.2.2.1
  dsimp only at *
  rw [a,q.more,q.more,a,b]
  refine ⟨rfl,by rw [offset,offset,prefixSame _ (by omega)],?_,?_,?_,(extra g w.2.2).2,
    w.2.2,c,?_⟩
  · rw [u,records,(operands g).1,e];simp
  · rw [d,records,(operands g).2.1];simp
  · rw [t,c,decide_eq_true (by omega)]
  have := (q.timeFork g w.2.2).2
  omega

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel

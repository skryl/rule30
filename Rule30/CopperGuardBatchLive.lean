import Rule30.CopperGuardBatchTrain

/-!
The first marked step consumes the second *generated* bit. The
quiet branch never triggers. Neither compiled queue empties.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open Siren (packet plain Burst)

theorem onset (s n j t : Nat) (b : Bool) :
    Burst (current s n j b t).tape ↔
      ∃ i, 4*i<t ∧ tag.marked (Siren.after (start s n j b) i) :=
  (Siren.test _).symm.trans (Siren.onset ..)

theorem trigger (s n j : Nat) :
    Siren.First tag (start s n j false) (span s j+1) := by
  let v := false::rep wordOut (3*j)
  let m := span s j
  have p : current s n j false (4*(m+1)) =
      packet tag (m+1) (some true::plain v) := by
    rw [Nat.mul_succ,shift]
    have e : current s n j false (4*m)=
        packet tag m (some true::some true::plain v) := load s n j false
    rw [e,Siren.cycle,silence _ (by unfold m span pad;omega),List.append_nil]
  have a : ¬Burst (current s n j false (4*(m+1))).tape := by
    rw [p];exact Siren.clear (true::v)
  have f (i : Nat) (h : i<m+1) : ¬tag.marked (Siren.after (start s n j false) i) :=
    fun x => a ((onset ..).mpr ⟨i,by omega,x⟩)
  refine ⟨?_,f⟩
  have z : Burst (current s n j false (4*(m+1)+4)).tape := by
    rw [shift,p,Siren.cycle,alarm _ (by unfold m span pad;omega)]
    exact (Siren.occurs _).mpr (by simp)
  obtain ⟨i,h,b⟩ := (onset ..).mp z
  have : i=m+1 := by by_cases t : i<m+1;exact False.elim (f _ t b);omega
  rwa [this] at b

theorem quiet (s n j i : Nat) (h : j≤s) :
    ¬tag.marked (Siren.after (start s n j true) i) := by
  intro x
  have a : Burst (current s n j true (rank s n+12*(i+1))).tape :=
    (onset ..).mpr ⟨i,by omega,x⟩
  rw [quietLoop _ _ _ _ h] at a
  exact (Siren.clear _) a

theorem marked (s n j : Nat) (h : j≤s) (b : Bool) :
    Halts CTS.next tag.marked (start s n j b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(trigger s n j).1⟩ rfl
  exact iff_of_false (fun ⟨i,x⟩ => quiet _ _ _ i h x) (by decide)

theorem noBurst (s n j t : Nat) (h : j≤s) :
    ¬Burst (current s n j true t).tape := by
  intro x
  obtain ⟨i,_,f⟩ := (onset ..).mp x
  exact quiet _ _ _ i h f

private theorem frozen (s : CTS.Config program) (h : CTS.halted s) (i : Nat) :
    iterateSource CTS.next s i=s := by
  have e : CTS.next s=s := by
    cases s with
    | mk ph w =>
      change w=[] at h
      subst w;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [iterateSource,e,ih]

theorem livePair (s n j : Nat) (h : j≤s) (b : Bool) (t : Nat) :
    live program (input s n j b) t := by
  intro i _ a
  have stopped (k : Nat) (p : i≤k) : (current s n j b k).tape=[] := by
    rw [show k=i+(k-i) by omega,shift,Siren.after,frozen (current s n j b i) a]
    exact a
  cases b
  · have f := stopped (4*(head s j+i)) (by omega)
    rw [train] at f
    change Siren.render (Siren.train (writes j+i))=[] at f
    have z := Siren.lengthTrain (writes j+i)
    rw [f,List.length_nil] at z;unfold writes at z;omega
  have f := stopped (rank s n+12*i) (by omega)
  rw [quietLoop _ _ _ _ h] at f
  exact List.cons_ne_nil true _ f

end Rule30.Copper.GuardBatch

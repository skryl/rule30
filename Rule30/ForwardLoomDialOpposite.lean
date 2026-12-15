import Rule30.ForwardLoomDialFixed

/-! Neither the program bits nor the surviving tape change at
the two compared launches. One fixed reference parses both. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision raw shape)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (n : Nat)

theorem earlierTag {i : Nat} {v : Bits} (l : i≤index n)
    (g : (atStep n i).tape=true::v)
    (k : Nat) (w : Bits) (u : precision k w≤address n+1) :
    (ref n).parse (sampleAt n (start n (entry n)) (ageAt n i)) k w=true ↔
      k=3*i ∧ w=true::v := by
  have a := date n l
  rw [g] at a
  exact leading n _ _ a _ _ u

theorem opposite {m : Nat} (l : m≤n) :
    let i := writer n m
    let x := start n (entry n)
    let y := variant n i
    let u := ageAt n i
    ∃v,(atStep n i).tape=true::v ∧
      (ref n).parse (sampleAt n x u) (3*i) (true::v)=true ∧
      (ref n).parse (sampleAt n y u) (3*i) (false::v)=true ∧
      ∀k w,precision k w≤address n+1 →
        ((ref n).parse (sampleAt n x u) k w=true ↔ k=3*i ∧ w=true::v) ∧
        ((ref n).parse (sampleAt n y u) k w=true ↔ k=3*i ∧ w=false::v) := by
  obtain ⟨v,g,_,h⟩ := sourceWriter n l
  have z : (atStep n (writer n m)).tape=true::v := by rw [g];rfl
  have a : writer n m≤index n := by omega
  have d (b : Bool) : precision (3*writer n m) (b::v)≤address n+1 := by
    rw [precision,List.length_cons,address]
    rw [List.length_cons] at h
    omega
  exact ⟨v,z,(earlierTag n a z _ _ (d true)).mpr ⟨rfl,rfl⟩,
    (lagged n a z _ _ (d false)).mpr ⟨rfl,rfl⟩,
    fun _ _ u => ⟨earlierTag n a z _ _ u,lagged n a z _ _ u⟩⟩

end Rule30.SparseTag.Ratio.Dial

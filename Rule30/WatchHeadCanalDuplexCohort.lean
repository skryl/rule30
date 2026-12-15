import Rule30.WatchHeadCanalDuplexSelective

/-! At the same input length there can be as many different
necessary trial indices as desired. Each is uniquely exposed by a
one-cell intervention on an actual, forever active negative tape. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse breaks)
open Cable.Duplex (valid)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

def flagsFor (p i : Nat) (c : Bool) : Bits :=
  c::(List.replicate i true++List.replicate (p-i) false)

theorem geometry {p i : Nat} (h : i≤p) (c : Bool) :
    (flagsFor p i c).length=p+1 ∧ mode (flagsFor p i c)=c ∧ shiftBy (flagsFor p i c)=i := by
  refine ⟨?_,rfl,?_⟩
  · simp only [flagsFor,List.length_cons,List.length_append,List.length_replicate];omega
  simp [shiftBy,flagsFor,List.count_replicate]

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem prior (i : Nat) (w : i<delay xs n) :
    let m := cell B xs n i
    let z := atTrial B xs n b i
    let d := (waitBits xs++beginBits n)[i]?.getD false
    Cable.Duplex.read z m=(d,d) ∧ z m=(b || mode xs) ∧ run z 9 (m-7)=(b || mode xs) := by
  let s := waitBits xs++beginBits n
  have l : i<s.length := by
    have h := offsetLength xs n
    rw [earlier,diagonal,List.length_map] at h
    exact h.symm ▸ w
  have v := List.take_append_drop i s
  rw [List.drop_eq_getElem_cons l] at v
  have r := pairs B xs n b a
  rw [earlier,←show diagonal (s.take i)++(s[i],s[i])::diagonal (s.drop (i+1))=
     diagonal (waitBits xs++beginBits n) by
       simpa only [diagonal,List.map_append,List.map_cons,s] using congrArg diagonal v,
     List.append_assoc,List.cons_append] at r
  have g : (diagonal (s.take i)).length=i := by
    rw [diagonal,List.length_map,List.length_take_of_le (Nat.le_of_lt l)]
  have h := observe B xs n b a r g
  dsimp only at *
  rw [diagonal_ok,Bool.and_true] at h
  have e : (waitBits xs++beginBits n)[i]?.getD false=s[i] := by
    change s[i]?.getD false=_
    rw [List.getElem?_eq_getElem l];rfl
  rw [e]
  exact ⟨h.1,h.2.1,by rw [h.2.2,h.2.1,Cable.Duplex.act,beq_self_eq_true,Bool.and_true]⟩

omit a in
theorem cohort {p i : Nat} (h : i≤p) (r : size (p+1) n≤B) :
    let ys := flagsFor p i true
    let k := i+14*n+1
    (raw ys n false).length=size (p+1) n ∧ mode ys=true ∧ delay ys n=k ∧
    0<k ∧ k<count B ys n ∧
    ∀v<count B ys n,∀j : Bool,((∃d,lost (edited B ys n false v j) d) ↔ v=k) := by
  let ys := flagsFor p i true
  have g := geometry h true
  have f : size ys.length n≤B := by rw [show ys.length=p+1 from g.1];exact r
  have d : delay ys n=i+14*n+1 := by rw [delay,show shiftBy ys=i from g.2.2]
  have l := inside B ys n f
  rw [d] at l
  refine ⟨?_,g.2.1,d,Nat.zero_lt_succ _,l,?_⟩
  · rw [Tide.length,g.1]
  intro v h j
  have q := (selective B ys n false f v h j).2.1
  simpa only [show mode ys=true from g.2.1,d,true_and] using q

omit a in
theorem uniform : (clock B xs n b).P=2^28 ∧
    (clock B xs n b).tap (address xs.length n+1)=ray B := ⟨period,selected B xs n b⟩

end Rule30.SparseTag.Tide.Duplex.Challenge

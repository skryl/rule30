import Rule30.WatchHeadCanalSquareSeparation

/-! Even allowing an arbitrary choice of finite scanner after
seeing the input length, no uniform state bound suffices. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count)

def scale (B r M : Nat) := multiple M*2^r*(8*B+M+1)-1

theorem monotone {i j : Nat} (h : i≤j) : multiple i ∣ multiple j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.dvd_refl _
  | succ j ih =>
    by_cases q : i=j+1
    · rw [q];exact Nat.dvd_refl _
    rw [show multiple (j+1)=multiple j*(j+1) from rfl]
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem uniformSize (B r M : Nat) :
    let n := scale B r M
    8*B≤n ∧ 3*r+1≤Depth.rounds (baseIndex n) ∧
      B≤(exposed n).length ∧ (exposed n).Nodup ∧
      (∀i,i∈exposed n → Witness n i ∧ ∃z,decoy n i z) ∧
      ∀ (S : Type) (s : Count S) (op : S → Bool → S),s.size≤M →
        ∀i≤n,∀z,Same op (defect n i z) (intact n) := by
  let k := multiple M*2^r*(8*B+M+1)
  let n := scale B r M
  have a : 8*B+M+1≤k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Square.positive _) (Nat.two_pow_pos _))
  have c : side n=k := Nat.sub_add_cancel (by omega)
  have b : 8*B≤n := by unfold side at c;omega
  have d : 2^r∣side n := by
    rw [c]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ (multiple M)) (Nat.dvd_mul_right _ _)
  have u := divisible n r d
  obtain ⟨g,v,e⟩ := many n
  refine ⟨b,?_,?_,v,fun i p => ⟨e _ p,actualDecoy n i p⟩,?_⟩
  · change _≤Depth.rounds (baseIndex n)
    rw [depth];omega
  · change B≤(exposed n).length;omega
  intro S s op l i h z
  have m := monotone l
  have w : Stable op (side n) := by
    rw [c]
    exact stabilize s op k (by omega) (Nat.dvd_trans m
      (Nat.dvd_trans (Nat.dvd_mul_right _ (2^r)) (Nat.dvd_mul_right _ _)))
  exact w.everywhere i z h

theorem afterLength (B r M : Nat) {S : Type} (s : Count S) (op : S → Bool → S)
    (x : S) (accept : S → Bool) (l : s.size≤M) :
    let n := scale (B+1) r M
    B+1≤(exposed n).length ∧
      ∀i,i∈exposed n → ∃z,decoy n i z ∧
        accept ((intact n).foldl op x)=accept ((defect n i z).foldl op x) := by
  obtain ⟨_,_,a,_,p,g⟩ := uniformSize (B+1) r M
  refine ⟨a,?_⟩
  intro i h
  obtain ⟨w,z,d⟩ := p i h
  exact ⟨z,d,congrArg accept ((g S s op l i (Nat.le_of_lt w.1) z) x).symm⟩

end Rule30.SparseTag.Square.Pivot

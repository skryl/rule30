import Rule30.TransitEvenWaves

/-!
Every sufficiently long register contains exponentially many seeds
of even strided period. Their bits at a fixed spacing can be chosen
freely.
-/
namespace Rule30.Transit.Even
open Arithmetic

def block : Bool → Patch 1065 68
  | false => shortPatch.join (longPatch.join (longPatch.join longPatch))
  | true => longPatch.join (shortPatch.join (longPatch.join longPatch))

theorem sample (b : Bool) : (block b).v 55 0 = b := by cases b <;> rfl

theorem pack (n : Nat) {k : Nat} (h : 1065*n+1632310 ≤ k) (x : Tape) :
    ∃ d, ∃ a : Patch k d, d%34 = 1 ∧ ∀ i, i < n → a.v (1065*i+55) 0 = x i := by
  induction n generalizing k x with
  | zero =>
    obtain ⟨u,w,rfl,hd⟩ := lengths (k:=k) (by omega)
    exact ⟨_,(shortPatch.pieces u).join (longPatch.pieces w),hd,fun _ lt => by omega⟩
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, k=1065+j := ⟨k-1065,by omega⟩
    obtain ⟨d,a,hd,u⟩ := ih (k:=j) (by omega) (fun i => x (i+1))
    refine ⟨_,(block (x 0)).join a,by omega,?_⟩
    intro i lt
    change Patch.place _ _ _ _ = _
    cases i with
    | zero =>
      rw [Patch.left _ _ _ _ (by omega)]
      exact sample _
    | succ i =>
      rw [show 1065*(i+1)+55=1065+(1065*i+55) by omega,Patch.right]
      change a.v (1065*i+55) (34+34) = _
      rw [a.cycle,show 34=0+34 from rfl,a.cycle]
      exact u i (by omega)

/-- Each one of the n selected raw bits can be prescribed
independently. The strided period of every seed divides 34 and
is even. -/
theorem many (n : Nat) {k : Nat} (h : 1065*n+1632310 ≤ k) (x : Tape) :
    ∃ v, Wave v k ∧ (∀ i, v (i+34*k) = v i) ∧
      (∀ t, ¬ Capacity.Matches k v (Capacity.rows v k (2*t+1))) ∧
      ∀ i, i < n → v (1065*i+55) = x i := by
  obtain ⟨d,a,hd,u⟩ := pack n h x
  refine ⟨a.row,a.wave (by omega) hd,a.period (by omega),a.even (by omega) hd,?_⟩
  intro i lt
  have b := a.start_row (1065*i+55) 0 (by omega)
  simpa only [Nat.zero_mul,Nat.add_zero] using b.trans (u i lt)

end Rule30.Transit.Even

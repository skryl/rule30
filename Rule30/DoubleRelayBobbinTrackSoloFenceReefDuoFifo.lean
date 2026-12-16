import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoSource

/-! Every initial and generated character is identified with a true later CTS command. Consecutive packets tile a variable-length interval with no overlaps or omissions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Letter.Array (group snoc)

variable {w v u : Word} {p : Data} {n i j k : Nat}

theorem split (p : Data) (e : i≤n) :
    sentWord p n=sentWord p i++group (msg p) i (n-i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega),show n-i=n-(i+1)+1 by omega,group,←List.append_assoc,
        sentWord,sentWord,snoc,Nat.zero_add]

theorem later (h : lineAt w k=v++u) :
    ∃z,lineAt w (k+v.length)=u++z := by
  induction v generalizing k u with
  | nil => exact ⟨[],by simpa using h⟩
  | cons b v ih =>
    rw [List.cons_append] at h
    have a := pop h
    rw [List.append_assoc] at a
    obtain ⟨z,t⟩ := ih a
    rw [List.append_assoc,show k+1+v.length=k+(b::v).length by simp;omega] at t
    exact ⟨_,t⟩

theorem fifo (p : Data) (e : i<n) :
    ∃z,lineAt (input p n) (rank p n i)=msg p i++z := by
  have g := (midway p n).trans (split p (Nat.le_of_lt e))
  rw [current,show n-i=n-i-1+1 by omega,group] at g
  obtain ⟨z,h⟩ := later g
  rw [mass,List.append_assoc,show 3*n+(i+amount p i)=rank p n i by unfold rank;omega] at h
  exact ⟨_,h⟩

theorem order (a : lineAt w k=v++u) (e : j<v.length) :
    (lineAt w (k+j)).head?=v[j]? := by
  induction j generalizing v u k with
  | zero =>
    cases v with
    | nil => simp at e
    | cons x v => rw [Nat.add_zero,a];rfl
  | succ j ih =>
    cases v with
    | nil => simp at e
    | cons x v =>
      rw [List.cons_append] at a
      have h := pop a
      rw [List.append_assoc] at h
      rw [show k+(j+1)=k+1+j by omega,List.getElem?_cons_succ]
      exact ih h (by simpa using e)

theorem original (p : Data) (e : i<n) (l : j<3) :
    (lineAt (input p n) (3*i+j)).head?=(cmd p i)[j]? := by
  have a := stage p (Nat.le_of_lt e)
  rw [current,show n-i=n-i-1+1 by omega,group,List.append_assoc] at a
  exact order a l

theorem appended (p : Data) (e : i<n) (l : j<(msg p i).length) :
    (lineAt (input p n) (rank p n i+j)).head?=(msg p i)[j]? := by
  obtain ⟨_,h⟩ := fifo p e
  exact order h l

/-- No holes or duplicated commands. The last address is 4n plus
the number of long words. -/
theorem coverage (p : Data) (n : Nat) {a : Nat} (l : 3*n≤a)
    (r : a<4*n+amount p n) :
    ∃i<n,∃j<(msg p i).length,a=rank p n i+j := by
  have f (k : Nat) (a₁ : a<rank p n k) :
      ∃i<k,∃j<(msg p i).length,a=rank p n i+j := by
    induction k with
    | zero => rw [rank,amount] at a₁;omega
    | succ k ih =>
      by_cases e : a<rank p n k
      · obtain ⟨i,h,w⟩ := ih e
        exact ⟨i,by omega,w⟩
      rw [following] at a₁
      exact ⟨k,by omega,a-rank p n k,by omega,by omega⟩
  exact f n (by unfold rank;omega)

theorem apart (p : Data) (n : Nat) (e : i<k) (l : j<(msg p i).length) :
    rank p n i+j<rank p n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [following]
    by_cases a : i=k
    · subst k;omega
    have := ih (by omega)
    omega

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef

import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterCut

/-! All-tick classification on arbitrary masks, and the narrower one-mark halting criterion. A direct code uses one independently editable site for each triple. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open Door
variable {g n i j : Nat} {b : Bits} {p : Data}

theorem earliest {m : Nat} (h : m<n) (a : b m=true) :
    ∃i<n,Leading b i ∧ b i=true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∀j<m,b j=false
    · exact ⟨m,h,e,a⟩
    simp only [Classical.not_forall,Bool.not_eq_false] at e
    obtain ⟨j,l,z⟩ := e
    exact ih j l (by omega) z

/-- On unrestricted data the detector means an activated letter.
Only the single-mark subfamily below identifies this with halting. -/
theorem detected (v : 2≤g) (n : Nat) (p : Data) :
    (∃t,bell (board g n p) t) ↔ ∃i<n,mark p i=true := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    have a : ∀j<n,mark p j=false := fun j l =>
      Bool.eq_false_iff.mpr (fun q => no ⟨j,l,q⟩)
    rw [plain a] at h
    exact Reef.quiet t h
  rintro ⟨j,l,m⟩
  obtain ⟨i,h,a,b⟩ := earliest l m
  exact ⟨_,(first h v a b).2.2.1⟩

theorem sensor (v : 2≤g) (n : Nat) (p : Data) :
    (∃t,flash (board g n p) 0 t) ↔ ∃i<n,mark p i=true := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    have a : ∀j<n,mark p j=false := fun j l =>
      Bool.eq_false_iff.mpr (fun q => no ⟨j,l,q⟩)
    rw [plain a] at h
    exact quiet _ (by decide) t h
  rintro ⟨j,l,m⟩
  obtain ⟨i,h,a,b⟩ := earliest l m
  exact ⟨_,(first h v a b).2.1.1⟩

theorem unmarked (s k : Nat) (h : ∀j, s≤j → j<s+k → b j=false) :
    group (send ∘ b) s k=pad k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [group,Function.comp_apply,h s (by omega) (by omega),
        ih (s+1) (fun j l a => h j (by omega) (by omega))]
    rfl

theorem front (u : Leading b i) (l : i≤n) :
    source n b=pad i++head i n b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (fun j e => u j (by omega)) (by omega),head,
        show n-i=n-(i+1)+1 by omega,group,Function.comp_apply,u i (by omega),
        ←List.append_assoc]
    have m : pad i++send false=pad (i+1) := Penta.Heddle.move neutral i
    rw [m];rfl

theorem unique (l : i<n) (u : ∀j<n,j≠i → b j=false) :
    source n b=input n i (b i) := by
  rw [front (i:=i) (fun j e => u j (by omega) (by omega)) (by omega),
      head,show n-i=n-i-1+1 by omega,group,unmarked _ _
        (fun j a h => u j (by omega) (by omega))]
  rfl

theorem halt (l : i<n) (v : 2≤g) (u : ∀j<n,j≠i → mark p j=false) :
    (∃t,bell (board g n p) t) ↔ halts (source n (mark p)) := by
  rw [detected v,unique l u,Letter.exact l]
  constructor
  · rintro ⟨j,h,a⟩
    by_cases q : j=i
    · rwa [←q]
    rw [u _ h q] at a
    contradiction
  exact fun h => ⟨i,l,h⟩

/-- One independent input cell per initial triple. Both encoded
words and the allocation are independent of any chosen sender. -/
def direct (b : Bits) : Data := fun j => (false,!(b j))

@[simp] theorem directMark (b : Bits) : mark (direct b)=b := by
  funext j
  simp [mark,direct,Stream.mark]

theorem separate (v : 2≤g) (e : i<n) (b : Bits) :
    board g n (direct b) (loc g n i+3)=(!b i) := by
  rw [alone e v (by omega) (by omega),change,if_neg (by omega),if_pos rfl,
      cycle (j:=3) (by unfold loc;omega)]
  unfold direct
  cases b i <;> rfl

theorem single (b c : Bits) (h : ∀j,j≠i → b j=c j) {s : Int}
    (a : s≠loc g n i+3) :
    board g n (direct b) s=board g n (direct c) s := by
  have z (j : Nat) : change (loc g n j) (direct b j) s=change (loc g n j) (direct c j) s := by
    by_cases v : j=i
    · subst j;simp [direct,change,a]
    rw [direct,direct,h j v]
  simp only [board,z]

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef

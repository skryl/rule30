import Rule30.FlareForestMask

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

def indices (p : Program) := List.ofFn fun i : Phase p => i

def weight (p : Program) (f : Mask p) := ((indices p).filter f).length

theorem member (p : Program) (i : Phase p) : i∈indices p := by
  apply List.mem_iff_getElem?.2
  refine ⟨i.val,?_⟩
  simp [indices,List.getElem?_eq_getElem]

variable {p : Program} {f g : Mask p} {e n : Nat}

theorem strictDrop (h : ∀ i,g i=true → f i=true) (z : g≠f) :
    weight p g<weight p f := by
  have u : ∃ i,f i=true ∧ ¬g i=true := by
    apply Classical.byContradiction
    intro a
    apply z
    funext i
    cases v : g i
    · cases w : f i
      · rfl
      exact False.elim (a ⟨i,w,by simp [v]⟩)
    exact (h i v).symm
  have q : (fun a => g a && f a)=g := by
    funext i
    cases v : g i
    · rfl
    rw [h i v];rfl
  have t : ((indices p).filter f).filter g=(indices p).filter g := by
    rw [List.filter_filter,q]
  rw [weight,weight,←t,List.length_filter_lt_length_iff_exists]
  obtain ⟨i,w,v⟩ := u
  exact ⟨i,List.mem_filter.2 ⟨member p i,w⟩,v⟩

theorem budget (h : layer p e (n+1)≠layer p e n) :
    n+1+weight p (layer p e (n+1))≤p.size := by
  induction n with
  | zero =>
    have z := strictDrop (decreasing p e 0) h
    have b : weight p (layer p e 0)≤p.size := by
      simpa only [indices,List.length_ofFn] using
        (List.length_filter_le (layer p e 0) (indices p))
    omega
  | succ n ih =>
    have v : layer p e (n+1)≠layer p e n := by
      intro b
      apply h
      exact congrArg (roll p e) b
    have g := ih v
    have z := strictDrop (decreasing p e (n+1)) h
    omega

theorem stable (p : Program) (e : Nat) : roll p e (lasting p e)=lasting p e := by
  apply Classical.byContradiction
  intro h
  have g := budget (p:=p) (n:=p.size) (e:=e) h
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest

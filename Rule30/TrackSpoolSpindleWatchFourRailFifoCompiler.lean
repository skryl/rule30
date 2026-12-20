import Rule30.TrackSpoolSpindleWatchFourRailFifoLocal

/-!
Specialize the normalization argument in LampStopOctaveCompiler
to the independent seven-word carrier alphabet. Every map on the
seven values requires exactly 105 plates after padding. Their
individual physical widths and times can differ.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo

def next (n : Nat) : Fin 7 := ⟨6-n,by omega⟩
def build (f : Fin 7 → Fin 7) : Nat → List Gate
  | 0 => []
  | n+1 =>
    let j := next n
    if ¬∀k : Fin 7,k.val<j.val → f k≠f j then
      merge j (f j) ++ build f n
    else
      build (exchange j (f j) ∘ f) n ++ swap j (f j)

def compile (f : Fin 7 → Fin 7) := build f 7

theorem decode_size (n k : Nat) : (decode n k).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [decode,List.length_cons,ih]

theorem build_size (f : Fin 7 → Fin 7) (n : Nat) : (build f n).length=15*n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [build]
    split
    · rw [List.length_append,merge,decode_size,ih];omega
    · rw [List.length_append,swap,decode_size,ih];omega

theorem size (f : Fin 7 → Fin 7) : (compile f).length=105 := build_size f 7

private def Ready (f : Fin 7 → Fin 7) (n : Nat) :=
  ∀ i,i.val<n → (f i).val≤i.val ∧ f (f i)=f i

private theorem build_correct (n : Nat) (h : n≤7) (f : Fin 7 → Fin 7)
    (g : Ready f (7-n)) (i : Fin 7) (l : 7-n≤i.val ∨ f i=i) :
    execute (build f n) i=f i := by
  induction n generalizing i f with
  | zero =>
    have e : f i=i := l.resolve_left (by omega)
    exact e.symm
  | succ n ih =>
    let j := next n
    have d : j.val=7-(n+1) := by change 6-n=7-(n+1);omega
    have e : j.val+1=7-n := by omega
    rw [build]
    split
    · rename_i u
      have v : ∃ k : Fin 7,k.val<j.val ∧ f k=f j := by
        apply Classical.byContradiction
        exact fun g => u (fun k hk r => g ⟨k,hk,r⟩)
      obtain ⟨k,hk,r⟩ := v
      change k.val<j.val at hk
      change f k=f j at r
      have c := g k (by omega)
      rw [r] at c
      have a : Ready f (7-n) := by
        intro t ht
        by_cases p : t=j
        · rw [p];exact ⟨by omega,c.2⟩
        exact g t (by omega)
      rw [execute_append,merge_correct]
      by_cases p : i=j
      · rw [if_pos p,p]
        exact (ih (by omega) f a (f j) (.inr c.2)).trans c.2
      rw [if_neg p]
      exact ih (by omega) f a i (by omega)
    · rename_i u
      let y := exchange j (f j) ∘ f
      have w (t : Fin 7) (ht : t.val<j.val) : y t=f t := by
        have b := (g t (by omega)).1
        have a : f t≠f j := (Decidable.not_not.mp u) t ht
        simp only [y,Function.comp_apply,exchange,if_neg (show f t≠j by omega),if_neg a]
      have r : y j=j := by
        simp only [y,Function.comp_apply,exchange]
        split <;> simp [*]
      have a : Ready y (7-n) := by
        intro t ht
        by_cases p : t=j
        · rw [p,r];exact ⟨Nat.le_refl _,r⟩
        have t' : t.val<j.val := by omega
        have b := g t (by omega)
        rw [w t t',w (f t) (by omega)]
        exact b
      have b : 7-n≤i.val ∨ y i=i := by
        by_cases p : i=j
        · exact .inr (p.symm ▸ r)
        by_cases q : i.val<j.val
        · exact .inr ((w i q).trans (l.resolve_left (by omega)))
        exact .inl (by omega)
      rw [execute_append,ih (by omega) y a i b,swap_correct]
      exact exchange_twice j (f j) (f i)

theorem correct (f : Fin 7 → Fin 7) (i : Fin 7) : execute (compile f) i=f i :=
  build_correct 7 (by decide) f (by intro k hk;omega) i (.inl (by omega))

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo

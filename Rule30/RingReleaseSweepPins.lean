import Rule30.RingReleaseSweepBoard

/-! On the actual input every initial site is a constant, a literal of
one independent data field, or a function of the gate alone. We do
not install the generated AND or any partial gate evaluation. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem append (a b : Word) (i : Nat) :
    tape (a++b) i=if i<a.length then tape a i else tape b (i-a.length) := by
  unfold tape
  split
  · rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by omega)]

theorem pins {d i : Nat} {s u : Op}
    (x : i=0 → s.x=u.x) (y : 3+3*d≤i → i<12+3*d → s.y=u.y)
    (g : tap d+1≤i → s.gate=u.gate) : tape (raw d s) i=tape (raw d u) i := by
  have l (s : Op) : (first s.x ++ gap d ++ second s.y).length=12+3*d := by
    simp [first,gap,second];omega
  have m (s : Op) : (first s.x ++ gap d).length=3+3*d := by simp [first,gap];omega
  have q (s : Op) : (first s.x).length=3 := rfl
  simp only [raw,append,List.length_append,List.length_singleton,lead_length]
  split
  · split
    · simp only [lead,append,l,m,q]
      split
      · split
        · split
          · cases i with
            | zero => rw [x rfl]
            | succ i => simp [first,tape]
          rfl
        rw [y (by omega) (by omega)]
      rfl
    rfl
  rw [g (by omega)]

def Local (a : Op → Bool) : Prop :=
  (∀s t : Op,s.x=t.x → a s=a t) ∨
  (∀s t : Op,s.y=t.y → a s=a t) ∨
  (∀s t : Op,s.gate=t.gate → a s=a t)

theorem separated (d i : Nat) : Local (fun s => steps (tape (raw d s)) d i) := by
  by_cases p : i≤2*d
  · left;intro s t h
    exact local_steps d i fun _ _ _ => pins (fun _ => h) (by intros;omega)
      (by unfold tap;intros;omega)
  by_cases r : i<12+5*d
  · right;left;intro s t h
    exact local_steps d i fun _ _ _ => pins (by intros;omega) (fun _ _ => h)
      (by unfold tap;intros;omega)
  right;right;intro s t h
  exact local_steps d i fun _ _ _ => pins (by intros;omega) (by intros;omega) (fun _ => h)

theorem oneField (n i : Nat) :
    ∃ a : Program → Bool, (a=(fun _ => false) ∨ ∃j<n,∃c,Local c ∧ a=(fun f => c (f j))) ∧
      ∀ f g,a f=a g → board f dark n i=board g dark n i := by
  induction n generalizing i with
  | zero => exact ⟨_,.inl rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    by_cases p : i<width (delay n)
    · refine ⟨_,.inr ⟨n,by omega,_,separated (delay n) i,rfl⟩,fun f g h => ?_⟩
      rw [build,build,left _ _ p,left _ _ p];exact h
    obtain ⟨a,l,h⟩ := ih (i-width (delay n))
    refine ⟨a,?_,fun f g e => ?_⟩
    · rcases l with b|⟨j,l,c,t⟩
      · exact .inl b
      exact .inr ⟨j,by omega,c,t⟩
    rw [build,build,put,put,if_neg p,if_neg p,h _ _ e]

end Rule30.RingRelease.Sweep

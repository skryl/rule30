import Rule30.DoubleLiveCore

/-!
The two unary beads meet at sites zero and two at tick 59. Single
physical cells then give the conjunction, equivalence and NOR of the
two occupancy bits. This happens on every command even with an
arbitrary right half-line in the initial row.
-/
namespace Rule30.Double.Live

private def model (p q : Bool) : Nat → Nat → Bool
  | 0, 0 => !p
  | 0, i+1 => decide ((i+1)%2=0)
  | k+1, 0 => if k=1 then !q else true
  | k+1, i+1 => localRule (model p q k i) (model p q k (i+1)) (model p q k (i+2))

private theorem table : ∀ p q : Bool,
    model p q 0 2=true ∧ model p q 2 1=false ∧ model p q 2 2=(!p) ∧
    model p q 4 1=(p && q) ∧ model p q 4 2=(p == q) ∧ model p q 6 2=(!(p || q)) := by
  decide +kernel

variable {x : Row} {b c : Train}

private theorem modeled (h : Fits x b c) (n k i : Nat) (small : k≤6) (bound : k+i≤10) :
    run x (64*n+57+k) i=model (b n) (c n) k i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact (h.emit _).trans (level_b _ _ n)
    | succ i =>
      let y := run x (64*n+12)
      have high (t : Nat) (l : t<45) : run y t 0=true := by
        unfold y
        rw [← run_add,h.emit,level_high _ _ (by omega) (by omega)]
      have a := Pulse.five_pairs high (i/2) 45 (by omega) (by decide)
      unfold y at a
      rw [← run_add,show 64*n+12+45=64*n+57+0 by omega] at a
      rw [model]
      by_cases e : (i+1)%2=0
      · rw [decide_eq_true e,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+2 by omega]
        exact a.2
      rw [decide_eq_false e,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+1 by omega]
      exact a.1
  | succ k ih =>
    cases i with
    | zero =>
      rw [Int.natCast_zero,h.emit,model]
      split
      · rename_i e
        rw [show 64*n+57+(k+1)=64*n+59 by omega,level_c]
      rw [level_high _ _ (by omega) (by omega)]
    | succ i =>
      rw [Nat.add_succ,run,step,show (↑(i+1:Nat):Int)-1=↑i by omega,
        show (↑(i+1:Nat):Int)+1=↑(i+2:Nat) by omega,
        ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega),model]

theorem Fits.heads (h : Fits x b c) (n : Nat) :
    run x (64*n+57) 0=(!b n) ∧ run x (64*n+57) 2=true ∧
    run x (64*n+59) 0=(!c n) ∧ run x (64*n+59) 1=false ∧ run x (64*n+59) 2=(!b n) := by
  obtain ⟨u,v,w,_⟩ := table (b n) (c n)
  exact ⟨(h.emit _).trans (level_b _ _ _),(modeled h n 0 2 (by decide) (by decide)).trans u,
    (h.emit _).trans (level_c _ _ _),(modeled h n 2 1 (by decide) (by decide)).trans v,
    (modeled h n 2 2 (by decide) (by decide)).trans w⟩

theorem Fits.compare (h : Fits x b c) (n : Nat) :
    run x (64*n+61) 1=(b n && c n) ∧ run x (64*n+61) 2=(b n == c n) ∧
    run x (64*n+63) 2=(!(b n || c n)) := by
  obtain ⟨_,_,_,u,v,w⟩ := table (b n) (c n)
  exact ⟨(modeled h n 4 1 (by decide) (by decide)).trans u,
    (modeled h n 4 2 (by decide) (by decide)).trans v,
    (modeled h n 6 2 (by decide) (by decide)).trans w⟩

/-- A phase-free enable for two occupied trains. -/
theorem Fits.both (h : Fits x b c) (t : Nat) :
    (run x t 0=false ∧ run x t 2=false) ↔ ∃ n, t=64*n+59 ∧ b n=true ∧ c n=true := by
  constructor
  · rintro ⟨u,v⟩
    by_cases e : t%64=57
    · obtain ⟨n,rfl⟩ : ∃ n, t=64*n+57 := ⟨t/64,by omega⟩
      rw [(h.heads n).2.1] at v
      exact Bool.noConfusion v
    by_cases f : t%64=59
    · obtain ⟨n,rfl⟩ : ∃ n, t=64*n+59 := ⟨t/64,by omega⟩
      obtain ⟨_,_,a,_,d⟩ := h.heads n
      rw [a] at u
      rw [d] at v
      exact ⟨n,rfl,by simpa using v,by simpa using u⟩
    rw [h.emit,level_high _ _ e f] at u
    exact Bool.noConfusion u
  rintro ⟨n,rfl,u,v⟩
  obtain ⟨_,_,a,_,d⟩ := h.heads n
  rw [a,d,u,v];decide

end Rule30.Double.Live

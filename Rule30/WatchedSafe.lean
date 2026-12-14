import Rule30.WatchedEncoding

/-!
Thirty allowed prefixes admit arbitrary data beyond them. A visit
to one of the prefixes permanently inhibits reporting.
-/
namespace Rule30.Watched

def Match (x y n : Nat) := ∀ i<n, x.testBit i=y.testBit i

variable {x y n : Nat}

theorem Match.tick (h : Match x y (n+1)) (c : Bool) :
    Match (Watched.tick c x) (Watched.tick c y) n := by
  intro i hi
  cases i with
  | zero => rw [tick_zero,tick_zero,h _ (by omega),h _ (by omega)]
  | succ i => rw [tick_next,tick_next,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Match.next (h : Match x y (n+4)) : Match (Watched.next x) (Watched.next y) n := by
  have a : Match (x <<< 1) (y <<< 1) (n+5) := by
    intro i hi
    cases i with
    | zero => simp [Nat.testBit_shiftLeft]
    | succ i => simp [Nat.testBit_shiftLeft,h i (by omega)]
  have e : Match (pass x) (pass y) (n+1) := (((a.tick false).tick true).tick true).tick true
  intro i hi
  rw [Watched.next,Watched.next,Nat.testBit_shiftRight,Nat.testBit_shiftRight,e _ (by omega)]

theorem Match.clip (h : Match x y n) : x%2^n=y%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · simp [Nat.testBit_mod_two_pow,h i hi]
  simp [Nat.testBit_mod_two_pow,hi]

theorem initial (x n : Nat) : Match x (x%2^n) n := by
  intro i hi
  simp [Nat.testBit_mod_two_pow,hi]

theorem Match.mark (h : Match x y 4) : Watched.mark x=Watched.mark y := by
  rw [Watched.mark,Watched.mark,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]

def zone : List Nat :=
  [53,82,309,338,565,594,821,850,1106,1333,1362,1618,1845,1874,2101,
   2130,2357,2386,2613,2642,2869,2898,3026,3154,3381,3410,3666,3893,3922,4050]

def Locked (w : Nat) := w%2^12∈zone

private theorem table : ∀ a∈zone,
    (a%16=2 ∨ a%16=5) ∧ mark a=false ∧
    ∀ j : Fin 16, let b := next (a+4096*j.val)
                  b%2^12∈zone ∧ b%16=7-a%16 := by decide +kernel

theorem Locked.stable (h : Locked x) :
    (x%16=2 ∨ x%16=5) ∧ mark x=false ∧ Locked (next x) ∧
    next x%16=7-x%16 := by
  obtain ⟨l,q,b⟩ := table _ h
  have c := b ⟨(x/4096)%16,by omega⟩
  change next (x%4096+4096*((x/4096)%16))%4096∈zone ∧
    next (x%4096+4096*((x/4096)%16))%16=7-(x%4096)%16 at c
  rw [show x%4096+4096*((x/4096)%16)=x%2^(12+4) by omega,
    show (x%4096)%16=x%16 by omega] at c
  rw [show (x%2^12)%16=x%16 by omega] at l
  have eq := (initial x (12+4)).next.clip
  have m : Match x (x%2^12) 4 := fun i hi => initial x _ i (by omega)
  exact ⟨l,m.mark.trans q,by unfold Locked;rw [eq];exact c.1,by omega⟩

theorem Locked.forever (h : Locked x) (n : Nat) : Locked (word x n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [succ];exact ih.stable.2.2.1

theorem Locked.alternates (h : Locked x) (n : Nat) :
    word x (n+1)%16=7-word x n%16 := by
  rw [succ]
  exact (h.forever n).stable.2.2.2

theorem Locked.silent (h : Locked x) : ¬ alarm.eventually (row x) := by
  rw [detects]
  rintro ⟨n,a⟩
  exact Bool.false_ne_true (((h.forever n).stable.2.1).symm.trans a)

theorem suspended (w n : Nat) (h : live w n) (a : Locked (word w n)) :
    ¬ alarm.eventually (row w) := by
  rintro ⟨t,p⟩
  by_cases u : t<4*n
  · exact prior h t (by omega) p
  apply a.silent
  refine ⟨t-4*n,?_⟩
  rw [← orbit h,←run_add,Nat.add_sub_of_le (by omega)]
  exact p

/-- Only the first eight bits need initialization. -/
theorem armed (w : Nat) (p : w%256=82) : Locked w := by
  have a : ∀ k : Fin 16, 82+256*k.val ∈ zone := by decide +kernel
  have c := a ⟨(w/256)%16,by omega⟩
  change 82+256*((w/256)%16)∈zone at c
  rw [show 82+256*((w/256)%16)=w%2^12 by omega] at c
  exact c

end Rule30.Watched

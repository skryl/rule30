import Rule30.NorSweep

/-!
The passes of a common parity read the same right-moving addresses.
For every finite binary history, infinitely many such addresses have
exactly those commands on successive selected passes. The initial row,
passes and alignment are independent of the requested history.
-/
namespace Rule30.NorSweep
open Counter Pulse

/-- Four index steps leave room to recover the complete three-cell
gate on every earlier pass. -/
structure Family where
  parity : Nat
  index : Nat → Nat
  aligned : ∀ i, tap (index i) % 2 = parity
  spaced : ∀ {i j}, i < j → index i + 4 ≤ index j

private def Often (p : Nat) := ∀ n, ∃ k ≥ n, tap k%2 = p

private theorem common : ∃ p, Often p := by
  by_cases h : Often 0
  · exact ⟨0,h⟩
  simp only [Often,Classical.not_forall,not_exists] at h
  obtain ⟨n,h⟩ := h
  exact ⟨1,fun m => ⟨m+n,by omega,by have := h (m+n);omega⟩⟩

theorem families : Nonempty Family := by
  obtain ⟨p,often⟩ := common
  let select (n : Nat) := Classical.choose (often n)
  have chosen (n : Nat) : n ≤ select n ∧ tap (select n)%2=p :=
    Classical.choose_spec (often n)
  let idx : Nat → Nat := Nat.rec (motive:=fun _ => Nat) (select 0) (fun _ k => select (k+4))
  have next (i : Nat) : idx (i+1) = select (idx i+4) := rfl
  refine ⟨p,idx,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (chosen 0).2
    | succ i => rw [next];exact (chosen _).2
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rw [next]
    apply Nat.le_trans _ (chosen _).1
    by_cases same : i = j
    · rw [same];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (by omega)

variable (f : Family)

theorem Family.order {i j : Nat} (h : i < j) : f.index i < f.index j := by
  have := f.spaced h
  omega

def Family.time (k s : Nat) := visit (f.index k) s
def Family.site (s : Nat) := address f.parity s

theorem Family.later {i j : Nat} (h : i < j) (s : Nat) :
    f.time i s < f.time j s :=
  NorSweep.later (f.order h) ((f.aligned _).trans (f.aligned _).symm) _

theorem Family.here {i s : Nat} (h : warm (f.index i) ≤ s) :
    Gate (cell one (f.time i s)) (f.site s) (command (f.index i) s) (value (f.index i) s) := by
  rw [Family.site,← f.aligned i]
  exact gate h

/-- A common half-line of addresses is covered from any finite list
of selected passes. The next address arrives one tick later. -/
theorem Family.cover {m s : Nat} (h : warm (f.index m) ≤ s) (i : Nat) (hi : i < m)
    (k : Nat) :
    Gate (cell one (f.time i s + k)) (f.site s - 2*k)
      (command (f.index i) (s+k)) (value (f.index i) (s+k)) ∧
    value (f.index i) (s+k+1) =
      nor (command (f.index i) (s+k)) (value (f.index i) (s+k)) := by
  have ok := warm_mono (Nat.le_of_lt (f.order hi))
  have w : warm (f.index i) ≤ s+k := by omega
  rw [show f.time i s + k = f.time i (s+k) by unfold Family.time visit;omega,
    show f.site s - 2*k = f.site (s+k) by unfold Family.site address;omega]
  exact ⟨f.here w,transfer w⟩

private theorem set_bit (i s d : Nat) (h : warm i ≤ s) (z : Bool) :
    ∃ t, (t=s ∨ t=s+2^i) ∧ command i (t+d) = z := by
  by_cases e : command i (s+d) = z
  · exact ⟨s,.inl rfl,e⟩
  refine ⟨s+2^i,.inr rfl,?_⟩
  rw [show s+2^i+d=s+d+2^i by omega,flip_command (by omega)]
  cases z <;> simp_all

/-- This chooses an address in the fixed orbit. It does not change
the initial row, the list of sweeps or their relative delays. -/
theorem Family.histories (n lower : Nat) (w : Nat → Bool) :
    ∃ s ≥ lower, warm (f.index n) ≤ s ∧
      ∀ k < n, command (f.index k) s = w k := by
  induction n generalizing lower with
  | zero => exact ⟨lower+warm (f.index 0),by omega,by omega,by simp⟩
  | succ n ih =>
    obtain ⟨s,big,ok,word⟩ := ih (lower+warm (f.index (n+1)))
    have pos := Nat.two_pow_pos (f.index n)
    obtain ⟨t,change,bit⟩ := set_bit _ s 0 ok (w n)
    refine ⟨t,by omega,by omega,?_⟩
    intro k hk
    by_cases last : k=n
    · rw [last];exact bit
    have lt : k<n := by omega
    rcases change with rfl|rfl
    · exact word k lt
    rw [keep_command (f.order lt) ok,word _ lt]

theorem Family.realizes (n lower : Nat) (w : Nat → Bool) :
    ∃ s ≥ lower, ∀ k < n,
      Gate (cell one (f.time k s)) (f.site s) (w k) (value (f.index k) s) ∧
      cell one (f.time k s+1) (f.site s-1) =
        nor (w k) (value (f.index k) s) := by
  obtain ⟨s,big,ok,word⟩ := f.histories n lower w
  refine ⟨s,big,?_⟩
  intro k hk
  have here := f.here (Nat.le_trans (warm_mono (Nat.le_of_lt (f.order hk))) ok)
  rw [word _ hk] at here
  refine ⟨here,?_⟩
  rw [tick,here.high,Int.sub_add_cancel,show f.site s-1+2 = f.site s+1 by omega,
    here.op,here.data]
  simp [nor]

/-- The first gate of a pair has two zero inputs and a high output.
The second gate has a high command and a low output. These are
actual changes on a single orbit. -/
def Contrast (i j s : Nat) :=
  command i s = false ∧ value i s = false ∧ command j s = true

theorem Contrast.shift {i j k s : Nat} (a : i+4 ≤ k) (b : j < k)
    (h : Contrast i j s) (warmk : warm k ≤ s) : Contrast i j (s+2^k) := by
  unfold Contrast at *
  rwa [keep_command (by omega : i < k) warmk,keep_value a warmk,keep_command b warmk]

private theorem zero_input {i s : Nat} (hs : warm i ≤ s)
    (op : command i (s+1) = false) :
    ∃ d ≤ 1, command i (s+d) = false ∧ value i (s+d) = false := by
  cases p : value i (s+1) with
  | false => exact ⟨1,Nat.le_refl _,op,p⟩
  | true =>
    rw [transfer hs] at p
    refine ⟨0,by decide,?_⟩
    simpa [nor] using p

private theorem arrange {i j s : Nat} (lt : i+4 ≤ j) (warmj : warm j ≤ s) :
    ∃ t ≥ s, (t = s ∨ t = s+2^i ∨ t = s+2^j ∨ t = s+2^i+2^j) ∧
      ∃ d ≤ 1, Contrast i j (t+d) := by
  have p := Nat.two_pow_pos i
  have q := Nat.two_pow_pos j
  have wi := Nat.le_trans (warm_mono (show i ≤ j by omega)) warmj
  obtain ⟨u,first,lo⟩ := set_bit i s 1 wi false
  obtain ⟨d,small,c,a⟩ := zero_input (by omega : warm i ≤ u) lo
  obtain ⟨t,second,hi⟩ := set_bit j u d (by omega) true
  refine ⟨t,by omega,?_,d,small,?_,?_,hi⟩
  · rcases first with rfl|rfl <;> rcases second with rfl|rfl <;> simp
  · rcases second with rfl|rfl
    · exact c
    rw [show u+2^j+d = u+d+2^j by omega,keep_command (by omega : i<j) (by omega),c]
  · rcases second with rfl|rfl
    · exact a
    rw [show u+2^j+d = u+d+2^j by omega,keep_value lt (by omega),a]

/-- For each pair of successive sweeps one of two neighboring addresses
has both a changed command and a changed result. A later finite
pigeonhole argument chooses a common address for many such pairs. -/
theorem Family.alternations (n lower : Nat) :
    ∃ s ≥ lower, warm (f.index (2*n)) ≤ s ∧
      ∀ k < n, ∃ d ≤ 1,
        Contrast (f.index (2*k)) (f.index (2*k+1)) (s+d) := by
  induction n generalizing lower with
  | zero => exact ⟨lower+warm (f.index (2*0)),by omega,by omega,by simp⟩
  | succ n ih =>
    obtain ⟨s,big,ok,prev⟩ := ih (lower+warm (f.index (2*(n+1))))
    let i := f.index (2*n)
    let j := f.index (2*n+1)
    have lt : i+4 ≤ j := f.spaced (by omega)
    have late : warm j ≤ s := by
      have := warm_mono (Nat.le_of_lt (f.order (show 2*n+1 < 2*(n+1) by omega)))
      unfold j
      omega
    obtain ⟨t,large,eq,data⟩ := arrange lt late
    refine ⟨t,by omega,by omega,?_⟩
    intro k hk
    by_cases last : k=n
    · rw [last];exact data
    obtain ⟨d,small,h⟩ := prev k (by omega)
    refine ⟨d,small,?_⟩
    have shift_i := h.shift (f.spaced (show 2*k < 2*n by omega))
      (f.order (by omega)) (by omega)
    have ja : f.index (2*k)+4 ≤ j := f.spaced (by omega)
    have jb : f.index (2*k+1) < j := f.order (by omega)
    rcases eq with rfl|rfl|rfl|rfl
    · exact h
    · rw [show s+2^i+d=s+d+2^i by omega];exact shift_i
    · rw [show s+2^j+d=s+d+2^j by omega];exact h.shift ja jb (by omega)
    rw [show s+2^i+2^j+d=s+d+2^i+2^j by omega]
    have := Nat.two_pow_pos i
    exact shift_i.shift ja jb (by unfold i at *;omega)

end Rule30.NorSweep

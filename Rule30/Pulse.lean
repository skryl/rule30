import Rule30.Cascade
import Rule30.Locality

/-!
Raw pulses on the incoming left edge can be gated by any finite number
of control cells and repeatedly toggle one target moving to the right.
A period argument separates the effects of successive pulses.
-/
namespace Rule30.Pulse

/-- Position j in the frame travelling right at one site per tick. -/
def cell (x : Row) (t : Nat) (j : Int) : Bool := run x t (j + t)

@[simp] theorem start (x : Row) (j : Int) : cell x 0 j = x j := by
  simp [cell, run]

theorem tick (x : Row) (t : Nat) (j : Int) : cell x (t+1) j =
    (cell x t j ^^ (cell x t (j+1) || cell x t (j+2))) := by
  unfold cell
  rw [run]
  unfold step localRule
  congr 2 <;> first | omega | (congr 1 <;> omega)

def Blank (x : Row) (L : Int) : Prop := ∀ i, L < i → x i = false

theorem front {x : Row} {L : Int} (blank : Blank x L)
    (t : Nat) (j : Int) (hj : L < j) : cell x t j = false := by
  have h := Cascade.ahead x L blank t (L-j) (by omega)
  unfold Cascade.frame at h
  rwa [show L + (t : Int) - (L-j) = j + t by omega] at h

theorem fixed {x : Row} {j : Int} (blank : Blank x j) (t : Nat) :
    cell x t j = x j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [tick, ih, front blank _ _ (by omega), front blank _ _ (by omega)]
    simp

/-- The right endpoint is fixed, so length L + m + 1 costs at most L + m
period doublings. Here m is the amount of extra storage left of target 0. -/
def delay (L m : Nat) : Nat := 2^(L+m)

theorem periodic {x : Row} {L : Nat} (blank : Blank x L)
    (t m : Nat) (j : Int) (hj : -(m:Int) ≤ j) :
    cell x (t + delay L m) j = cell x t j := by
  have blank' : ∀ i, (L:Int)-1 < i → cell x 1 i = cell x 0 i := by
    intro i hi
    by_cases e : i = L
    · subst i
      rw [fixed blank, start]
    · rw [front blank 1 i (by omega), front blank 0 i (by omega)]
  have last (k : Int) (hk : k < 0) :
      Cascade.frame x ((L:Int)-1) (0+1) k = Cascade.frame x ((L:Int)-1) 0 k := by
    have h := blank' (L-1-k) (by omega)
    unfold cell at h
    unfold Cascade.frame
    rw [show (L:Int)-1+(↑(0+1:Nat):Int)-k = (L:Int)-1-k+↑(1:Nat) by omega,
        show (L:Int)-1+(↑(0:Nat):Int)-k = (L:Int)-1-k+↑(0:Nat) by omega]
    exact h
  have h := Cascade.repeat_from_tail x ((L:Int)-1) 0 1 last (L+m) t (L-1-j) (by omega)
  simp only [Nat.zero_add, Nat.one_mul] at h
  unfold Cascade.frame at h
  unfold cell delay
  rw [show j + (↑(t + 2^(L+m):Nat):Int) =
      (L:Int)-1+↑(t+2^(L+m):Nat)-(L-1-j) by omega,
      show j + (t:Int) = (L:Int)-1+t-(L-1-j) by omega]
  exact h

/-- A command is exactly one raw site on the incoming diagonal. -/
def install (x : Row) (T : Nat) (p : Bool) : Row :=
  fun i => if i = 2*(T:Int) then p else x i

theorem shield {x : Row} {T : Nat} {p : Bool} {j : Int} {t : Nat}
    (before : j + 2*(t:Int) < 2*(T:Int)) : cell (install x T p) t j = cell x t j := by
  apply light_cone
  intro i _ hi
  exact if_neg (by omega)

def Clear (x : Row) (T : Nat) : Prop :=
  ∀ s : Nat, 0 < s → s ≤ T → cell x (T-s) (2*(s:Int)-1) = false

theorem guard (x : Row) (T : Nat) (p : Bool) :
    Clear (install x T p) T ↔ Clear x T := by
  unfold Clear
  constructor <;> intro h s hs hT
  · have hd := h s hs hT
    rwa [shield (by omega)] at hd
  · rw [shield (by omega)]
    exact h s hs hT

theorem advance {x : Row} {T : Nat} (blank : Blank x (2*(T:Int))) (m : Nat) :
    Clear x (T + delay (2*T) m) ↔ Clear x T := by
  have h : Blank x (↑(2*T:Nat)) := by simpa
  constructor
  · intro hc s hs hT
    rw [← periodic h (T-s) m _ (by omega),
      show T-s+delay (2*T) m = T+delay (2*T) m-s by omega]
    exact hc s hs (by omega)
  · intro hc s hs hT
    by_cases inside : s ≤ T
    · rw [show T+delay (2*T) m-s = T-s+delay (2*T) m by omega,
        periodic h _ m _ (by omega)]
      exact hc s hs inside
    exact front blank _ _ (by omega)

private theorem bit (a b c d : Bool) :
    (a ^^ (b || c)) ≠ (a ^^ (b || d)) ↔ c ≠ d ∧ b = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Trace the disagreement along the leading edge of the incoming signal. -/
theorem edge (x : Row) (T : Nat) (p : Bool) (t : Nat) (ht : t ≤ T) :
    cell (install x T p) t (2*((T:Int)-t)) ≠ cell x t (2*((T:Int)-t)) ↔
      p ≠ x (2*(T:Int)) ∧ ∀ s : Nat, T-t < s → s ≤ T →
        cell x (T-s) (2*(s:Int)-1) = false := by
  induction t with
  | zero =>
    simp [install]
    intro _ _ _ _
    omega
  | succ t ih =>
    rw [tick, tick, shield (by omega), shield (by omega),
      show 2*((T:Int)-↑(t+1:Nat))+2 = 2*((T:Int)-t) by omega,
      show 2*((T:Int)-↑(t+1:Nat))+1 = 2*(↑(T-t:Nat):Int)-1 by omega,
      bit, ih (by omega)]
    constructor
    · rintro ⟨⟨h, hc⟩, last⟩
      refine ⟨h, fun s _ _ => ?_⟩
      by_cases e : s = T-t
      · rwa [e, show T-(T-t) = t by omega]
      exact hc s (by omega) (by omega)
    · rintro ⟨h, hc⟩
      refine ⟨⟨h, fun s _ _ => hc s (by omega) (by omega)⟩, ?_⟩
      have last := hc (T-t) (by omega) (by omega)
      rwa [show T-(T-t) = t by omega] at last

theorem fire (x : Row) (T : Nat) (p : Bool) :
    cell (install x T p) T 0 ≠ cell x T 0 ↔ p ≠ x (2*(T:Int)) ∧ Clear x T := by
  simpa [Clear] using edge x T p T (by omega)

/-- Each odd site up to L is an independent control. Even spacers are zero.
The target x 0 and all negative sites are unconstrained. -/
structure Input (x : Row) (L : Nat) : Prop where
  blank : Blank x L
  spacer : ∀ i : Int, 0 < i → i % 2 = 0 → x i = false

/-- The first nonzero control encountered from the right always blocks the
signal. The remaining controls need no restrictions on their evolution. -/
theorem switches {x : Row} {L : Nat} (d : Input x L) {T : Nat} (wide : L < 2*T) :
    Clear x T ↔ Blank x 0 := by
  constructor
  · intro h
    have step (n : Nat) (hn : n ≤ L) : Blank x ((L:Int)-n) := by
      induction n with
      | zero => simpa using d.blank
      | succ n ih =>
        have old := ih (by omega)
        intro j hj
        by_cases large : (L:Int)-n < j
        · exact old j large
        have e : j = (L:Int)-n := by omega
        by_cases even : j % 2 = 0
        · exact d.spacer j (by omega) even
        let s := (j.toNat+1)/2
        have site : 2*(s:Int)-1 = j := by unfold s; omega
        have guard := h s (by omega) (by omega)
        rw [site, e, fixed old] at guard
        rwa [e]
    simpa using step L (by omega)
  · intro h s hs _
    exact front h _ _ (by omega)

/-- A deliberately conservative schedule. Actual return periods from finite
search can be dramatically smaller than this uniform, data-independent bound. -/
def time (L m : Nat) : Nat → Nat
  | 0 => delay L m
  | n+1 => let t := time L m n; t + delay (2*t) m

theorem later (L m n : Nat) : time L m n < time L m (n+1) := by
  rw [time]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem mono (L m : Nat) {i j : Nat} (h : i ≤ j) : time L m i ≤ time L m j := by
  induction j with
  | zero => simp [show i = 0 from by omega]
  | succ j ih =>
    by_cases lt : i ≤ j
    · exact Nat.le_trans (ih lt) (Nat.le_of_lt (later L m j))
    simp [show i = j+1 from by omega]

theorem wide (L m : Nat) : L < 2 * time L m 0 := by
  have h : L + m < delay L m := Nat.lt_two_pow_self
  rw [time]
  omega

/-- Commands are numbered from zero. Only the first n commands are installed.
Command bits are disjoint from the entire operand area. -/
def code (x : Row) (L m : Nat) (p : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => install (code x L m p n) (time L m n) (p n)

theorem fresh {x : Row} {L : Nat} (d : Input x L) (m : Nat) (p : Nat → Bool) (n : Nat) :
    ∀ i, 2*(time L m n:Int) ≤ i → code x L m p n i = false := by
  induction n with
  | zero =>
    intro i hi
    have := wide L m
    exact d.blank i (by omega)
  | succ n ih =>
    intro i hi
    have := later L m n
    rw [code, install, if_neg (by omega)]
    exact ih i (by omega)

theorem support {x : Row} {L : Nat} (d : Input x L) (m : Nat) (p : Nat → Bool) (n : Nat) :
    Blank (code x L m p (n+1)) (2*(time L m n:Int)) := by
  intro i hi
  rw [code, install, if_neg (by omega)]
  exact fresh d m p n i (by omega)

/-- Every prefix has the same physical guard condition for its next pulse.
Earlier pulses need not be removed or modified. -/
theorem transparency {x : Row} {L : Nat} (d : Input x L)
    (m : Nat) (p : Nat → Bool) (n : Nat) :
    Clear (code x L m p n) (time L m n) ↔ Blank x 0 := by
  induction n with
  | zero => exact switches d (wide L m)
  | succ n ih =>
    rw [time, advance (support d m p n) m, code, guard, ih]

/-- Arbitrary future commands cannot have reached the indicated cone. -/
theorem unchanged (x : Row) (L m : Nat) (p : Nat → Bool) {n N : Nat} (le : n ≤ N)
    {j : Int} {t : Nat} (cut : j + 2*(t:Int) < 2*(time L m n:Int)) :
    cell (code x L m p N) t j = cell (code x L m p n) t j := by
  induction N with
  | zero => rw [show n = 0 by omega]
  | succ N ih =>
    by_cases e : n = N+1
    · rw [e]
    have lt : n ≤ N := by omega
    have := mono L m lt
    rw [code, shield (by omega), ih lt]

/-- Every input site is copied literally into the initial configuration. -/
theorem data_site (x : Row) (L m : Nat) (p : Nat → Bool) (N : Nat)
    (j : Int) (hj : j ≤ L) : code x L m p N j = x j := by
  have := wide L m
  simpa [code] using unchanged x L m p (n:=0) (N:=N) (by omega) (j:=j) (t:=0) (by omega)

/-- Every program bit is copied literally into its own physical site. -/
theorem program_site (x : Row) (L m : Nat) (p : Nat → Bool)
    {n N : Nat} (h : n < N) : code x L m p N (2*(time L m n:Int)) = p n := by
  have := later L m n
  have eq := unchanged x L m p (n:=n+1) (N:=N) h (j:=2*(time L m n:Int)) (t:=0) (by omega)
  rw [start, start, code, install, if_pos rfl] at eq
  exact eq

/-- Bits in the pulse program combine by XOR. -/
def parity (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity p n ^^ p n

private theorem bit2 (a b p v u e : Bool)
    (prev : a = (v ^^ (e && u))) (curr : b ≠ a ↔ p ≠ false ∧ e = true) :
    b = (v ^^ (e && (u ^^ p))) := by
  subst a
  cases b <;> cases p <;> cases v <;> cases u <;> cases e <;> first | rfl | simp at curr

/-- A value of e = true denotes that every control site is false. -/
theorem unroll {x : Row} {L : Nat} (d : Input x L) (m : Nat)
    (p : Nat → Bool) (e : Bool) (enabled : Blank x 0 ↔ e = true) (n : Nat) :
    cell (code x L m p n) (time L m n) 0 = (x 0 ^^ (e && parity p n)) := by
  induction n with
  | zero =>
    have old := periodic d.blank 0 m 0 (by omega)
    simpa [code, time, parity] using old
  | succ n ih =>
    have h : Blank (code x L m p (n+1)) (↑(2*time L m n:Nat)) := by
      simpa using support d m p n
    rw [time, periodic h _ m _ (by omega), parity]
    apply bit2 _ _ _ _ _ _ ih
    rw [code, fire, fresh d m p n _ (by omega), transparency d m p n, enabled]

/-- On one Rule 30 orbit, each incoming raw command bit toggles the target
iff that bit is set and all control sites are zero. This holds for any
finite numbers of raw controls and commands, without intermediate edits. -/
theorem readout {x : Row} {L : Nat} (d : Input x L) (m : Nat)
    (p : Nat → Bool) (e : Bool) (enabled : Blank x 0 ↔ e = true)
    {n N : Nat} (h : n < N) :
    run (code x L m p N) (time L m n) (time L m n) =
      (x 0 ^^ (e && parity p (n+1))) := by
  have newer := later L m n
  have h' : Blank (code x L m p (n+1)) (↑(2*time L m n:Nat)) := by
    simpa using support d m p n
  have value := unroll d m p e enabled (n+1)
  rw [time, periodic h' _ m _ (by omega)] at value
  rw [← unchanged x L m p (N:=N) (n:=n+1) h (j:=0) (t:=time L m n) (by omega)] at value
  simpa [cell] using value

/-- At every checkpoint an arbitrary m-cell block of independent data
immediately left of the target has returned to its original value. -/
theorem preserved {x : Row} {L : Nat} (d : Input x L) (m : Nat)
    (p : Nat → Bool) {n N : Nat} (h : n < N)
    (j : Int) (lo : -(m:Int) ≤ j) (hi : j < 0) :
    cell (code x L m p N) (time L m n) j = x j := by
  rw [unchanged x L m p (n:=n) (Nat.le_of_lt h) (by omega)]
  clear h N
  induction n with
  | zero =>
    have old := periodic d.blank 0 m j lo
    simpa [code, time] using old
  | succ n ih =>
    have b : Blank (code x L m p (n+1)) (↑(2*time L m n:Nat)) := by
      simpa using support d m p n
    rw [time, periodic b _ m _ lo, code, shield (by omega), ih]

/-- Before each firing the entire original operand area reappears,
including every raw control, regardless of the preceding program. -/
theorem recall {x : Row} {L : Nat} (d : Input x L) (m : Nat)
    (p : Nat → Bool) {n N : Nat} (h : n < N)
    (j : Int) (lo : -(m:Int) ≤ j) (hi : j ≤ L) :
    cell (code x L m p N) (time L m n - time L m 0) j = x j := by
  have w := wide L m
  have bound := mono L m (show 0 ≤ n by omega)
  rw [unchanged x L m p (n:=n) (Nat.le_of_lt h) (by omega)]
  clear h N bound
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have b : Blank (code x L m p (n+1)) (↑(2*time L m n:Nat)) := by
      simpa using support d m p n
    have bound := mono L m (show 0 ≤ n by omega)
    rw [time.eq_2, show time L m n + delay (2*time L m n) m - time L m 0 =
      time L m n - time L m 0 + delay (2*time L m n) m by omega,
      periodic b _ m _ lo, code, shield (by omega), ih]

/-- The checkpoint output is a literal input to every later checkpoint.
If that one cell were changed, while all sites to its right stayed
fixed, the resulting disagreement would remain at speed +1 forever. -/
theorem live {x y : Row} {i : Int} (h : x i ≠ y i) (r : ∀ j, i < j → x j = y j)
    (t : Nat) : cell x t i ≠ cell y t i := by
  induction t with
  | zero => simpa
  | succ t ih =>
    have high (j : Int) (hj : i < j) : cell x t j = cell y t j :=
      light_cone (fun k lo _ => r k (by omega))
    rw [tick, tick, high (i+1) (by omega), high (i+2) (by omega)]
    simpa using ih

/-- k separate physical switches at sites 1,3,...,2k-1. The left argument
supplies arbitrary values at sites ≤ 0, including the target at 0. -/
def raw {k : Nat} (left : Row) (c : Fin k → Bool) : Row :=
  fun j => if j ≤ 0 then left j else if j % 2 = 0 then false else
    if h : j.toNat / 2 < k then c ⟨j.toNat/2,h⟩ else false

theorem raw_input {k : Nat} (left : Row) (c : Fin k → Bool) :
    Input (raw left c) (2*k-1) := by
  constructor
  · intro i hi
    rw [raw, if_neg (by omega)]
    split
    · rfl
    simp [show ¬i.toNat/2 < k by omega]
  · intro i hi even
    rw [raw, if_neg (by omega), if_pos even]

theorem raw_site {k : Nat} (left : Row) (c : Fin k → Bool) (a : Fin k) :
    raw left c (2*(a.val:Int)+1) = c a := by
  rw [raw, if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp; omega)

theorem all_zero {k : Nat} (left : Row) (c : Fin k → Bool) :
    Blank (raw left c) 0 ↔ ∀ a, c a = false := by
  constructor
  · intro h a
    rw [← raw_site left c, h _ (by omega)]
  · intro h i hi
    simp [raw, show ¬ i ≤ 0 by omega, h]

def enabled {k : Nat} (c : Fin k → Bool) : Bool := decide (∀ i, c i = false)

/-- For k = 2 this is a negative-control Toffoli at each checkpoint.
The controls are accessible at the earlier recall times. They need not
have their initial values at the instant of the target readout. -/
theorem controlled {k : Nat} (left : Row) (c : Fin k → Bool) (m : Nat)
    (p : Nat → Bool) {n N : Nat} (h : n < N) :
    let L := 2*k-1
    let T := time L m n
    run (code (raw left c) L m p N) T T =
      (left 0 ^^ (enabled c && parity p (n+1))) := by
  have eq : Blank (raw left c) 0 ↔ enabled c = true := by
    simp [all_zero, enabled]
  simpa [raw] using readout (raw_input left c) m p _ eq h

end Rule30.Pulse

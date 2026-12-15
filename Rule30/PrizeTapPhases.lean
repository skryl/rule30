import Rule30.PrizeTapSpacing
import Rule30.Lookup
import Rule30.PrizeDiscrepancy
import Rule30.TransitSweepData

/-!
The finite launch row from TransitSweepData has a period-16 prefix
through site 53207. All rows rooted at zero approach this prefix up
to phase. When the last agreed bit is high, the following bit is
forced after one update. At the four earlier low guards a suitable
phase choice makes the following bit agree immediately.

The resulting permanent marker shortens both center windows. The
same synchronized prefix contains the Lookup truth tables. Transport
from these rays supplies an exact center identity for every 16-bit
periodic word. Cancellation of the transport correction is still open.
-/

namespace Rule30.Prize.TapPhases
open Carrier Clock TapWindows
open Lookup (row iter)

private def packed := Transit.Sweep.Example.input

set_option exponentiation.threshold 90000
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- A calibrated reference seed from the moving-tape construction. -/
def reference := row packed

/-- Backwards reachability. Bit j of can t n marks positions where
agreement through j propagates at least n more cells in t ticks
ending at phase zero. We can wait, or advance if bit j is high. -/
private def can : Nat → Nat → Nat
  | _,0 => 2^53208-1
  | 0,_+1 => 0
  | t+1,n+1 => can t (n+1) ||| (iter packed (15-t%16) &&& (can t n >>> 1))

/-- Nine full cycles suffice for 50 further columns, from every
starting site in the indicated interval. -/
private theorem tested :
    (can 144 50 >>> 400) &&& (2^(53207-50+1-400)-1) = 2^(53207-50+1-400)-1 := by
  decide +kernel

variable {x : Row} {p k j d t s : Nat}

private theorem rooted : Root reference := by
  constructor
  · intro i hi; simp [reference,row,hi]
  · decide +kernel

private theorem recurs : Returns reference 53207 0 16 := by
  have check : ((iter packed 16 ^^^ packed) &&& (2^53208-1)) = 0 := by decide +kernel
  intro i hi
  by_cases neg : i < 0
  · rw [(rooted.after _).blank _ neg, (rooted.after _).blank _ neg]
  have same := congrArg (fun a => a.testBit i.toNat) check
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show i.toNat<53208 by omega),Bool.and_true,Nat.zero_testBit] at same
  simp only [reference, Nat.zero_add, Lookup.packed, row, neg, if_false, iter]
  exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ same

private theorem reduces (t : Nat) : Agree 53207 (ray reference t) (ray reference (t%16)) := by
  have rep := (recurs.later (Nat.zero_le (t%16))).times (t/16)
  unfold Returns at rep
  rw [Nat.mod_add_div] at rep
  exact rep

private theorem at_time (t j : Nat) (hi : j ≤ 53207) :
    ray reference t j = (iter packed (t%16)).testBit j := by
  rw [reduces t _ (by omega), reference, Lookup.packed]
  simp [row]

private def changes (p k : Nat) (d : Fin 16) :=
  (iter packed ((d.val+p)%16) ^^^ iter packed d.val) &&& (2^(k+1)-1)

private def Pulse (p k : Nat) := ∀ d : Fin 16, changes p k d = 2^k

private theorem pulses : Pulse 1 3 ∧ Pulse 2 8 ∧ Pulse 4 29 ∧ Pulse 8 400 := by
  unfold Pulse
  decide +kernel

private theorem Pulse.at_tick (pulse : Pulse p k) (hi : k ≤ 53207) (d : Nat) :
    Agree (k-1 : Int) (ray reference (d+p)) (ray reference d) ∧
      ray reference (d+p) k = !ray reference d k := by
  have delta (i : Nat) (le : i ≤ k) :
      (ray reference (d+p) i ^^ ray reference d i) = decide (k=i) := by
    rw [at_time _ _ (by omega), at_time _ _ (by omega)]
    have eq := congrArg (fun a => a.testBit i) (pulse ⟨d%16,by omega⟩)
    simpa only [changes, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow, decide_eq_true (show i<k+1 by omega),Bool.and_true,
      Nat.mod_add_mod] using eq
  constructor
  · intro i lt
    by_cases neg : i < 0
    · rw [(rooted.after _).blank _ neg, (rooted.after _).blank _ neg]
    have eq := delta i.toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), decide_eq_false (show k ≠ i.toNat by omega)] at eq
    exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ eq
  have eq := delta k (Nat.le_refl _)
  rw [decide_eq_true rfl] at eq
  exact (show ∀ a b : Bool, (a ^^ b)=true → a= !b by decide) _ _ eq

private def seen : Nat → Nat
  | 0 => 2^2 ||| 2^7 ||| 2^28 ||| 2^399
  | n+1 => seen n ||| iter packed n

private theorem exposure (j : Nat) (small : j < 53207)
    (skip : j ≠ 2 ∧ j ≠ 7 ∧ j ≠ 28 ∧ j ≠ 399) (d : Nat) :
    ∃ r < 16, ray reference (d+r) j = true := by
  have checked : seen 16 &&& (2^53207-1) = 2^53207-1 := by decide +kernel
  have witness (n : Nat) (h : (seen n).testBit j = true) :
      ∃ t < n, (iter packed t).testBit j = true := by
    induction n with
    | zero =>
      simp only [seen, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false skip.1.symm,
        decide_eq_false skip.2.1.symm, decide_eq_false skip.2.2.1.symm,
        decide_eq_false skip.2.2.2.symm] at h
      contradiction
    | succ n ih =>
      rw [seen, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨t,lt,on⟩ := ih h
        exact ⟨t,by omega,on⟩
      exact ⟨n,by omega,h⟩
  have on := congrArg (fun a => a.testBit j) checked
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true small, Bool.and_true] at on
  obtain ⟨t,lt,high⟩ := witness 16 on
  let r := (16+t-d%16)%16
  refine ⟨r,by unfold r; omega,?_⟩
  rw [at_time _ _ (by omega), show (d+r)%16=t by unfold r; omega]
  exact high

private def Aligned (x : Row) (t j : Nat) := ∃ d, Agree j (ray x t) (ray reference d)

private theorem onward (h : Agree j (ray x t) (ray reference d)) (r : Nat) :
    Agree j (ray x (t+r)) (ray reference (d+r)) := by
  rw [add, add]
  exact h.after r

private theorem Aligned.later (h : Aligned x t j) (late : t ≤ s) : Aligned x s j := by
  obtain ⟨d,agree⟩ := h
  exact ⟨d+(s-t),by simpa [Nat.add_sub_of_le late] using onward agree (s-t)⟩

private theorem extend (h : Agree j (ray x t) (ray reference d))
    (on : ray reference d j = true) :
    Agree (↑(j+1:Nat)) (ray x (t+1)) (ray reference (d+1)) := by
  intro i hi
  by_cases left : i ≤ j
  · exact onward h 1 i left
  rw [show i = j+1 by omega, advance, advance, Int.add_sub_cancel, h _ (by omega),
    h _ (by omega), on]
  simp [localRule]

private theorem use_pulse (h : Agree j (ray x t) (ray reference d)) (hi : j+1 ≤ 53207)
    (pulse : Pulse p (j+1)) : Aligned x t (j+1) := by
  obtain ⟨pre,opposite⟩ := pulse.at_tick hi d
  by_cases same : ray x t (↑(j+1:Nat)) = ray reference d (↑(j+1:Nat))
  · refine ⟨d, fun i bound => ?_⟩
    by_cases atEnd : i = ↑(j+1:Nat)
    · rwa [atEnd]
    exact h _ (by omega)
  refine ⟨d+p, fun i bound => ?_⟩
  by_cases atEnd : i = ↑(j+1:Nat)
  · rw [atEnd, opposite]
    exact Bool.eq_not_of_ne same
  exact (h i (by omega)).trans (pre i (by omega)).symm

private theorem starting (root : Root x) (j : Nat) (small : j ≤ 53207) : Aligned x (16*j) j := by
  induction j with
  | zero =>
    refine ⟨0, fun i hi => ?_⟩
    by_cases neg : i < 0
    · rw [(root.after _).blank i neg, (rooted.after _).blank i neg]
    rw [show i=0 by omega, (root.after _).high, (rooted.after _).high]
  | succ j ih =>
    obtain ⟨d,h⟩ := ih (by omega)
    by_cases skip : j ≠ 2 ∧ j ≠ 7 ∧ j ≠ 28 ∧ j ≠ 399
    · obtain ⟨r,lt,high⟩ := exposure j (by omega) skip d
      have step : Aligned x (16*j+r+1) (j+1) := ⟨_,extend (onward h r) high⟩
      exact step.later (by omega)
    have same : Aligned x (16*j) (j+1) := by
      rcases (show j=2 ∨ j=7 ∨ j=28 ∨ j=399 by omega) with rfl | rfl | rfl | rfl
      · exact use_pulse h small pulses.1
      · exact use_pulse h small pulses.2.1
      · exact use_pulse h small pulses.2.2.1
      · exact use_pulse h small pulses.2.2.2
    exact same.later (by omega)

private theorem reach {n : Nat} (time : (d+t)%16 = 0)
    (limit : j+n ≤ 53207) (possible : (can t n).testBit j = true)
    (aligned : Agree j (ray x s) (ray reference d)) :
    Agree (↑(j+n:Nat)) (ray x (s+t)) (ray reference (d+t)) := by
  induction t generalizing n d s j with
  | zero =>
    cases n with
    | zero => exact aligned
    | succ n => rw [can,Nat.zero_testBit] at possible; contradiction
  | succ t ih =>
    cases n with
    | zero => exact onward aligned _
    | succ n =>
      rw [can,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
        Bool.or_eq_true,Bool.and_eq_true] at possible
      rw [show s+(t+1)=s+1+t by omega, show d+(t+1)=d+1+t by omega]
      rcases possible with wait | ⟨on,go⟩
      · exact ih (by omega) limit wait (onward aligned 1)
      have high : ray reference d j = true := by
        rw [at_time _ _ (by omega), show d%16=15-t%16 by omega]
        exact on
      rw [show j+(n+1)=j+1+n by omega]
      rw [Nat.add_comm 1] at go
      exact ih (by omega) (by omega) go (extend aligned high)

private theorem block (h : Agree j (ray x s) (ray reference 0))
    (lo : 400 ≤ j) (hi : j+50 ≤ 53207) :
    Agree (↑(j+50:Nat)) (ray x (s+144)) (ray reference 0) := by
  have check := congrArg (fun a => a.testBit (j-400)) tested
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show j-400<53207-50+1-400 by omega), Bool.and_true, Nat.add_sub_of_le lo] at check
  have moved := reach (by decide : (0+144)%16 = 0) hi check h
  intro i small
  exact (moved i small).trans (reduces 144 i (by omega))

private theorem blocks (h : Agree 407 (ray x s) (ray reference 0))
    (n : Nat) (bound : n ≤ 1056) :
    Agree (↑(407+50*n:Nat)) (ray x (s+144*n)) (ray reference 0) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc, Nat.mul_succ 144,← Nat.add_assoc]
    exact block (ih (by omega)) (by omega) (by omega)

/-- The entire left prefix, including the first low site after 399,
synchronizes to a phase of a single reference orbit. The phase may
depend on the right exterior. -/
theorem synchronize (root : Root x) (late : 158591 ≤ t) :
    ∃ d < 16, Agree 53207 (ray x t) (ray reference d) := by
  obtain ⟨d,agree⟩ := starting root 407 (by decide)
  let r := (16-d%16)%16
  have beginAt : Agree 407 (ray x (16*407+r)) (ray reference 0) := by
    intro i hi
    have reduce := reduces (d+r) i (by omega)
    rw [show (d+r)%16=0 by unfold r; omega] at reduce
    exact (onward agree r i hi).trans reduce
  have endAt := blocks beginAt 1056 (Nat.le_refl _)
  have base : Aligned x (16*407+r+144*1056) 53207 := ⟨0,endAt⟩
  obtain ⟨e,eq⟩ := base.later (show 16*407+r+144*1056 ≤ t by unfold r; omega)
  exact ⟨e%16,by omega,fun i hi => (eq i hi).trans (reduces e i hi)⟩

private theorem aligned (root : Root x) (late : 158591 ≤ t) :
    Aligned x t 53207 := by
  obtain ⟨d,_,h⟩ := synchronize root late
  exact ⟨d,h⟩

/-- The first four power-of-two taps are independent of the right exterior. -/
theorem first_four (root : Root x) :
    Tap x 1 3 ∧ Tap x 2 8 ∧ Tap x 4 29 ∧ Tap x 8 400 := by
  obtain ⟨d,h⟩ := aligned root (Nat.le_refl _)
  have identify {r v : Nat} (pulse : Pulse r v) (pos : 0 < r) (hi : v ≤ 53207) :
      Tap x r v := by
    obtain ⟨i,a⟩ := root.clocks pos
    have rep : Returns x (v-1 : Int) 158591 r := by
      intro z lo
      exact (onward h r z (by omega)).trans
        (((pulse.at_tick hi d).1 z lo).trans (h z (by omega)).symm)
    have flip : ray x (158591+r+r) v ≠ ray x (158591+r) v := by
      rw [onward (onward h r) r _ (by omega), onward h r _ (by omega),
        (pulse.at_tick hi (d+r)).2]
      simp
    rw [← a.found pos rep flip]
    exact a
  exact ⟨identify pulses.1 (by decide) (by decide),
    identify pulses.2.1 (by decide) (by decide),
    identify pulses.2.2.1 (by decide) (by decide),
    identify pulses.2.2.2 (by decide) (by decide)⟩

/-- The synchronized prefix cannot contain a flip at delay 16. -/
theorem depth (root : Root x) (n : Nat) (a : Tap x (2^(n+4)) k) : 53208+21*n ≤ k := by
  induction n generalizing k with
  | zero =>
    obtain ⟨d,h⟩ := aligned root (Nat.le_refl _)
    have rep : Returns x 53207 158591 16 := by
      intro z lo
      exact (onward h 16 z lo).trans
        ((recurs.later (Nat.zero_le d) z lo).trans (h z lo).symm)
    have hi := a.outside rep
    omega
  | succ n ih =>
    obtain ⟨j,c⟩ := root.clocks (show 0 < 2^(n+4) from Nat.pow_pos (by decide))
    have prev := ih c
    have lt := c.before a (by rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.dvd_refl _)
    have gap := TapSpacing.spacing_even c a lt (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
    omega

private theorem fixed (root : Root x) (late : 158591 ≤ t) : ray x t 53207 = false := by
  have low : ∀ r : Fin 16, (iter packed r.val).testBit 53207 = false := by decide +kernel
  obtain ⟨d,h⟩ := aligned root late
  exact (h 53207 (by decide)).trans
    ((at_time d 53207 (by decide)).trans (low ⟨d%16,by omega⟩))

/-- No flip assumption at 53208 is needed. One high input latches
its successor, because 53207 is permanently low. -/
theorem outer_marker (root : Root x) : Marker x 53208 158608 := by
  obtain ⟨d,h⟩ := aligned root (Nat.le_refl _)
  obtain ⟨r,lt,high⟩ := exposure 53206 (by decide) (by decide) d
  have drive : ray x (158591+r) 53206 = true := (onward h r _ (by decide)).trans high
  have once : ∃ u, 158591 ≤ u ∧ u ≤ 158607 ∧ ray x u 53208 = true := by
    cases bit : ray x (158591+r) 53208 with
    | true => exact ⟨158591+r,by omega,by omega,bit⟩
    | false =>
      refine ⟨158591+r+1,by omega,by omega,?_⟩
      rw [advance, show (53208:Int)-2=53206 by decide, show (53208:Int)-1=53207 by decide,
        drive, fixed root (by omega), bit]
      rfl
  obtain ⟨u,lo,hi,on⟩ := once
  have stays (v : Nat) (hv : u < v) : ray x v 53209 = true := by
    induction v with
    | zero => omega
    | succ v ih =>
      rw [advance, show (53209:Int)-2=53207 by decide, show (53209:Int)-1=53208 by decide,
        fixed root (by omega)]
      by_cases eq : u = v
      · rw [← eq,on]; rfl
      simp [localRule,ih (by omega)]
  exact ⟨fun late => fixed root (by omega),fun late => stays _ (by omega)⟩

/-- Uniform center windows from a marker over 53000 sites inside
the left edge, valid as soon as the backward reach fits. -/
theorem windows (root : Root x) (late : 184957 ≤ s) (v : Bool) :
    ∃ t ≥ s, 5*t + (if v then 585278 else 159609) ≤ (if v then 16 else 8)*s ∧
      run x t 0 = v := by
  obtain ⟨d,dl,bit⟩ := (outer_marker root).window (q:=s-53208) (s:=s) (i:=0)
    (by omega) (by omega) (by omega) v
  refine ⟨s+d,by omega,?_,bit⟩
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem lookup_phase (t j : Nat) (hj : j < 34861) :
    ray reference t j = (Lookup.line ((10+t)%16)).testBit j := by
  have eq : ∀ d : Fin 16, (iter packed d.val &&& (2^34861-1)) =
      Lookup.line ((10+d.val)%16) := by decide +kernel
  rw [at_time t j (by omega), ← Nat.add_mod_mod]
  have bit := congrArg (fun a => a.testBit j) (eq ⟨t%16,by omega⟩)
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hj,Bool.and_true] using bit

private theorem ordered (f : Fin 16 → Bool) :
    ∃ j : Nat, j < 34861 ∧ ∃ d < 16, ∀ n : Nat,
      (Lookup.line ((d+n)%16)).testBit j = f ⟨n%16,by omega⟩ := by
  have inv : ∀ u : Fin 16, Lookup.phase (Lookup.phase u.val % 16) = u.val := by decide
  obtain ⟨j,d,hj,hd,h⟩ :=
    Lookup.truth_table (fun u => f ⟨Lookup.phase u.val%16,by omega⟩)
  refine ⟨j,hj,d,hd,fun n => ?_⟩
  have identity := inv ⟨n%16,by omega⟩
  have test := h ⟨Lookup.phase (n%16)%16,by omega⟩
  simpa only [identity,Nat.add_mod_mod,Nat.mod_mod] using test

/-- Every 16-bit periodic trace is present on some moving ray of
every rooted seed. The witnesses are a site and a phase in its
existing evolution, with no changes to the initial row. -/
theorem words (root : Root x) (f : Fin 16 → Bool) (late : 158591 ≤ s) :
    ∃ j : Nat, j < 34861 ∧ ∃ d < 16, ∀ n : Nat,
      ray x (s+d+n) j = f ⟨n%16,by omega⟩ := by
  obtain ⟨a,h⟩ := aligned root late
  obtain ⟨j,hj,b,hb,trace⟩ := ordered f
  let d := (16+b-(10+a)%16)%16
  refine ⟨j,hj,d,by unfold d; omega,fun n => ?_⟩
  rw [Nat.add_assoc, onward h (d+n) _ (by omega), lookup_phase _ _ hj,
    show (10+(a+(d+n)))%16=(b+n)%16 by unfold d; omega, trace]

/-- A prescribed periodic word and the corresponding path parity
give an exact decomposition of every other center bit, starting at
the indicated tick. The parity term remains uncontrolled. -/
theorem center_identity (f : Fin 16 → Bool) (late : 158591 ≤ s) :
    ∃ j : Nat, j < 34861 ∧ ∃ d < 16, ∀ n : Nat,
      run Counter.one (2*(s+d+n)-j) 0 =
        (f ⟨n%16,by omega⟩ ^^ Discrepancy.parity j (s+d+n-j)) := by
  obtain ⟨j,hj,d,hd,h⟩ := words Counter.root f late
  refine ⟨j,hj,d,hd,fun n => ?_⟩
  rw [← Discrepancy.center, show 2*(s+d+n)-j=j+2*(s+d+n-j) by omega,
    Discrepancy.anchored, Counter.read_eq, show j+(s+d+n-j)=s+d+n by omega,h]

end Rule30.Prize.TapPhases

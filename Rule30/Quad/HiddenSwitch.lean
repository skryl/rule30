import Rule30.Quad.HiddenTape
import Rule30.Cascade

/-!
One independent enable cell at 372 releases a stored bit at the other
end of the record. At tick 322 the output is enable AND data. Earlier
ticks on every ray below the record are unchanged. Both input bits and
every other record are present at the release tick.
-/
namespace Rule30.Quad.Hidden
open Packet Plan.Packed Ruler

def source (m : Row) (u : Bool) : Row := fun j =>
  if j=372 then u else bank m j

def High (x : Row) (m : Row) (u : Bool) := ∀ j≥0, x j=source m u j

theorem off (m : Row) : source m false=bank m := by
  funext j
  by_cases h : j=372
  · rw [h,source,if_pos rfl]
    have a := block m 1 0 (by decide)
    rw [show 372*1+↑(0:Nat)=(372:Int) by decide] at a
    exact (marks _).1.symm.trans a
  rw [source,if_neg h]

def marked (a u : Bool) : Nat := code a ^^^ (if u then 1 else 0)

def pair (a b u : Bool) := join 1 372 (code a) (marked b u)

def triple (a b c u : Bool) := join 1 744 (pair a b u) (code c)

variable {m q x y : Row} {u v : Bool}

theorem High.first (h : High x m u) : Has x 0 372 (code (m 0)) := by
  intro i hi
  rw [h _ (by omega),source,if_neg (by omega)]
  simpa using block m 0 i hi

theorem High.second (h : High x m u) : Has x 372 372 (marked (m 1) u) := by
  intro i hi
  rw [h _ (by omega),source]
  by_cases a : i=0
  · rw [a,if_pos (by omega)]
    exact (show ∀ b c, (marked b c).testBit 0=c by decide +kernel) _ _
  have eq := block m 1 i hi
  rw [Int.mul_one] at eq
  rw [if_neg (by omega),←eq,marked,Nat.testBit_xor]
  have one : (1:Nat).testBit i=false := by
    rw [show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
    simp [a,Ne.symm a]
  cases u <;> simp [one]

theorem High.pair (h : High x m u) : Has x 0 744 (Hidden.pair (m 0) (m 1) u) :=
  h.first.append h.second

theorem High.triple (h : High x m u) :
    Has x 0 1116 (Hidden.triple (m 0) (m 1) (m 2) u) := by
  apply h.pair.append (m:=372)
  intro i hi
  rw [h _ (by omega),source,if_neg (by omega)]
  exact block m 2 i hi

theorem High.high (h : High x m u) (t : Nat) (j : Int) (hj : 372<j) :
    frame x t j=frame (bank m) t j := by
  apply same (a:=373) _ t _ (by omega)
  intro i hi
  rw [h _ (by omega),source,if_neg (by omega)]

private def sample (z : Nat) : Bool × Bool :=
  (z.testBit 0,z.testBit 0 || z.testBit 1)

private def sameTrace (a b : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (sample a == sample b) && sameTrace (update 1 a) (update 1 b) n

private theorem sameTrace.atTick {a b n t : Nat} (h : sameTrace a b n=true) (ht : t<n) :
    sample (evolve a t)=sample (evolve b t) := by
  induction t generalizing a b n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sameTrace,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sameTrace,Bool.and_eq_true] at h
      rw [evolve,evolve]
      exact ih h.2 (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shieldCheck (a b u : Bool) :
    sameTrace (pair a b u) (pair false false false) 322=true := by
  decide +revert +kernel

private def key (x : Row) (t : Nat) :=
  (frame x t 0,frame x t 0 || frame x t 1)

private theorem keyEq (h : High x m u) {t : Nat} (ht : t<322) :
    key x t=sample (evolve (pair false false false) t) := by
  have e := h.pair.after t (m:=2) (by omega)
  rw [←sameTrace.atTick (shieldCheck (m 0) (m 1) u) ht,sample,key,frame,frame,
    e 0 (by decide),e 1 (by decide),show (0:Int)+↑t+↑(0:Nat)=0+↑t by omega,
    show (0:Int)+↑t+↑(1:Nat)=1+↑t by omega]

theorem protect (a : High x m u) (b : High y q v) (low : ∀ j<0,x j=y j)
    {t : Nat} (ht : t≤322) : ∀ j<0,frame x t j=frame y t j := by
  induction t with
  | zero => rw [origin,origin];exact low
  | succ t ih =>
    have eq := (keyEq a (t:=t) (by omega)).trans (keyEq b (by omega)).symm
    have prior := ih (by omega)
    intro j hj
    have tick (z : Row) : frame z (t+1) j =
        localRule (frame z t j) (frame z t (j+1)) (frame z t (j+2)) := by
      simp only [frame,run,step];congr 1 <;> congr 1 <;> omega
    rw [tick,tick,localRule,localRule,prior j hj]
    by_cases one : j+1=0
    · rw [one,show j+2=1 by omega]
      exact congrArg (fun r : Bool × Bool => frame y t j ^^ r.2) eq
    rw [prior (j+1) (by omega)]
    by_cases two : j+2=0
    · rw [two,show frame x t 0=frame y t 0 from congrArg Prod.fst eq]
    rw [prior (j+2) (by omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem releaseCheck (a b c u : Bool) :
    let z := evolve (triple a b c u) 322
    z.testBit 0=(u && a) ∧ z.testBit 1=true ∧ z.testBit 328=a ∧ z.testBit 372=u := by
  decide +revert +kernel

theorem High.release (h : High x m u) :
    frame x 322 0=(u && m 0) ∧ frame x 322 1=true ∧
    frame x 322 328=m 0 ∧ frame x 322 372=u := by
  have e := h.triple.after 322 (m:=373) (by decide)
  have good := releaseCheck (m 0) (m 1) (m 2) u
  exact ⟨(e 0 (by decide)).symm.trans good.1,
    (e 1 (by decide)).symm.trans good.2.1,(e 328 (by decide)).symm.trans good.2.2.1,
    (e 372 (by decide)).symm.trans good.2.2.2⟩

theorem High.returned (h : High x m u) (j : Int) (hj : 372<j) : frame x 322 j=x j := by
  rw [h.high _ _ hj,show 322=46*7 by decide,repeats,h _ (by omega),source,if_neg (by omega)]

theorem untouched (m : Row) (u : Bool) (j : Int) (hj : j<0 ∨ 372≤j) :
    frame (source m u) 322 j=source m u j := by
  have h : High (source m u) m u := fun _ _ => rfl
  rcases hj with hj|hj
  · have base : High (bank m) m false := by rw [High,off];exact fun _ _ => rfl
    have low : ∀ i<0, source m u i=bank m i := fun i hi => if_neg (by omega)
    rw [protect h base low (Nat.le_refl _) _ hj,show 322=46*7 by decide,repeats,low _ hj]
  by_cases e : j=372
  · rw [e,h.release.2.2.2,source,if_pos rfl]
  exact h.returned _ (by omega)

def span (k : Nat) := 46*2^(373+k)

theorem positive (k : Nat) : 0<span k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- The time bound suffices even for arbitrary contents of the k rays
immediately below the record. No claim of minimality is made. -/
theorem High.periodic (h : High x m u) (k t n : Nat) (j : Int) (hj : -↑k≤j) :
    frame x (t+span k*n) j=frame x t j := by
  have tail : ∀ i, i<0 → Cascade.frame x 372 (0+46) i=Cascade.frame x 372 0 i := by
    intro i hi
    have a := h.high 46 (372-i) (by omega)
    have b := h (372-i) (by omega)
    rw [source,if_neg (by omega)] at b
    rw [reset,←b] at a
    simpa only [Cascade.frame,frame,Nat.zero_add,run,Int.natCast_zero,Int.add_zero,
      show (372:Int)+↑(46:Nat)-i=372-i+↑(46:Nat) by omega] using a
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←ih]
    have a := Cascade.repeat_from_tail x 372 0 46 tail (373+k) (t+span k*n) (372-j) (by omega)
    simp only [Cascade.frame,Nat.zero_add] at a
    simpa only [frame,span,show ∀ r : Nat, (372:Int)+↑r-(372-j)=j+↑r by intro;omega] using a

end Rule30.Quad.Hidden

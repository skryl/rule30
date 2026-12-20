import Rule30.LampStopOctaveTimeoutCycle

/-!
No uniform non-erasing zero test at a fixed pair of cold ports.
The proof assumes one specified incoming pulse state, a fixed
initialization between the ports, and correctness on every continuation
allowed by the Arrival interface. It permits any output phase and
either output latency. It does not assume a bound on how much of the
eastern continuation the purported receiver uses.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Phase
open Bridge (Arrival)
open Ruler (frame)

variable {x y : Row} {j : Int} {p q t n m r : Nat} {s u w : State}

theorem multiples (h : ∀a,a<m*period n → Border (frame x a) j (p+a)) :
    Interval (frame x (m*period n)) x j n := by
  induction m with
  | zero => rw [Nat.zero_mul,Ruler.origin];exact fun _ _ _ => rfl
  | succ m ih =>
    rw [Nat.succ_mul] at h ⊢
    intro i l v
    exact (shift h i l v).trans (ih (fun a b => h a (by omega)) i l v)

private theorem synchronize (h : Arrival y j p s (m*period n+t))
    (e : ∀i,j≤i → x i=frame y (m*period n) i) :
    Arrival x j p s t := by
  have z : m*period n%34=0 := by
    rw [Nat.mul_mod,period_mod,Nat.mul_zero,Nat.zero_mod]
  have f (r : Nat) (i : Int) (l : j≤i) :
      frame x r i=frame y (m*period n+r) i := by
    rw [Ruler.add]
    exact Ruler.same e _ _ l
  refine ⟨?_,?_,by have := h.2.2;omega⟩
  · intro r a
    obtain ⟨b,c,d⟩ := (h.1 (m*period n+r) (by omega)).rephase
      (q:=p+r) (by omega)
    exact ⟨b,fun i l => by rw [f _ _ (by omega)];exact c i l,d⟩
  intro i l
  rw [f _ _ (by omega)]
  exact h.2.1 i l

private theorem unique (a : Arrival x j p s t) (v : Arrival x j p u r) :
    s=u ∧ t=r := by
  have e : t=r := by
    by_cases l : t<r
    · exact False.elim (a.2.1.breaks ((v.1 t l).rephase a.2.2))
    by_cases b : r<t
    · exact False.elim (v.2.1.breaks ((a.1 r b).rephase v.2.2))
    omega
  have z := a.2.2.symm.trans (by rw [e];exact v.2.2 : (p+t)%34=u.phase%34)
  refine ⟨?_,e⟩
  cases s <;> cases u <;> first | rfl | contradiction

/-- A delayed source can be relabelled as on time by choosing the
unconstrained eastern continuation of the on-time pulse. A receiver
which remains cold through that delay must then emit the very same
pulse at the same relative latency. -/
theorem collision (a : Arrival y j p w (m*period n))
    (v : Arrival y (j-↑n) q u (m*period n+r))
    (onTime : ∀x : Row, (∀i,i<j → x i=y i) → Arrival x j p w 0 →
      Arrival x (j-↑n) q s t) :
    s=u ∧ t=r := by
  let z : Row := fun i => if i<j then y i else frame y (m*period n) i
  have e : ∀i,i<j → z i=y i := by intro i l;unfold z;rw [if_pos l]
  have g : ∀i,j≤i → z i=frame y (m*period n) i := by
    intro i l
    unfold z
    rw [if_neg (by omega)]
  have f : ∀i,j-↑n≤i → z i=frame y (m*period n) i := by
    intro i l
    by_cases b : i<j
    · exact (e i b).trans (multiples a.1 i l b).symm
    exact g i (by omega)
  exact unique (onTime z e (synchronize (t:=0) a g)) (synchronize v f)

/-- An exact zero split which keeps the excess delay cannot be uniform.
This includes the variant with a fixed reduction in the positive branch
latency, whenever the resulting latency is nonnegative. A realizable
family of inputs can be restricted to exclude continuations. Here the
reader is required to work for all continuations of each pulse. -/
theorem noSplit {stock : Row} (m n : Nat)
    (available : ∀k,∃y : Row, Interval y stock j n ∧ Arrival y j p w (m*k))
    (read : ∀k,∀x : Row, Interval x stock j n → Arrival x j p w (m*k) →
      Arrival x (j-↑n) q (if k=0 then s else u) (m*k+(if k=0 then t else r)))
    (d : s≠u ∨ t≠r) : False := by
  have b : period n≠0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  obtain ⟨y,l,a⟩ := available (period n)
  have v := read _ y l a
  rw [if_neg b,if_neg b] at v
  have z : ∀x : Row, (∀i,i<j → x i=y i) → Arrival x j p w 0 →
      Arrival x (j-↑n) q s t := by
    intro x h g
    have c : Interval x stock j n := fun i f e => (h i e).trans (l i f e)
    simpa using read 0 x c (by simpa using g)
  obtain ⟨c,f⟩ := collision a v z
  exact d.elim (fun e => e c) (fun e => e f)

end Rule30.LampStop.Octave.Timeout

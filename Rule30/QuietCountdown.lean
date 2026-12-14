import Rule30.QuietWire

/-!
To protect the detector during long packets, the final padding includes
one extra 32-beat cycle. While a long packet is active, the unread suffix
then has enough cells to cover the detector's past cone since the last
packet boundary. The last 36 ticks of the test have a separate check.
-/

namespace Rule30.ClockLatch
open Packet CountRail
open Weighted (Op Q cells code width units act pad)
open Countdown (Loaded edge tick)

def Space : List Op → Prop
  | [] => True
  | c::u =>
    (∀ q, 12*beats (c::u) q + 12*units c q≤cells (c::u)+32) ∧ Space u

variable {x : Row} {q : Q} {u : List Op} {d t n a : Nat}

private theorem size (c : Op) (q : Q) : 12*units c q≤width c ∧ units c q≤19 :=
  by decide +revert +kernel

private theorem last_space (k : Nat) :
    Space (List.replicate k pad) ∧
    ∀ q, 12*beats (List.replicate k pad) q+8*k≤cells (List.replicate k pad) := by
  induction k with
  | zero => simp [Space,beats,cells]
  | succ k ih =>
    rw [List.replicate_succ,Space]
    have step (q : Q) := ih.2 (act pad q)
    refine ⟨⟨?_,ih.1⟩,?_⟩
    all_goals
      intro q
      have := step q
      rw [beats,cells,show units pad q=1 by simp [units],show width pad=20 by decide]
      omega

theorem add_space (u : List Op) : Space (u++List.replicate 32 pad) := by
  suffices Space (u++List.replicate 32 pad) ∧ ∀ q,
      12*beats (u++List.replicate 32 pad) q+256≤cells (u++List.replicate 32 pad) from this.1
  induction u with
  | nil => exact last_space _
  | cons c u ih =>
    rw [List.cons_append,Space]
    refine ⟨⟨?_,ih.1⟩,?_⟩
    all_goals
      intro q
      have := ih.2 (act c q)
      have h := size c q
      rw [beats,cells]
      omega

theorem far (h : Supply x (1-↑d+27) q u) (s : Space u)
    (bound : d≤12*beats u q+36) (left : t+37≤d) : ¬Flag (run x t) (-6) := by
  induction u generalizing q x t d with
  | nil => rw [beats] at bound;omega
  | cons c u ih =>
    rw [Space] at s
    by_cases lt : t<12*units c q
    · have f : Fabric x (1-↑d+27+40+↑(cells (c::u))) (c::u) :=
        ⟨by rw [Int.add_sub_cancel,Int.add_sub_cancel];exact h.guarded,h.ready.tape⟩
      have := s.1 q
      exact f.absent (by omega) (by omega)
    have v := h.next.2
    rw [show (1:Int)-↑d+27+↑(12*units c q:Nat)=1-↑(d-12*units c q:Nat)+27 by omega] at v
    have r := ih v s.2 (by rw [beats] at bound;omega)
      (by omega : t-12*units c q+37≤_)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at r
    exact r

private def miss (a d : Nat) :=
  agree (min d 7) (a >>> (d-7)) (0x54 >>> (7-d))=false

private theorem miss_ok (h : Has x (1-↑d) d a) (m : miss a d) : ¬Flag x (-6) := by
  intro hit
  suffices agree (min d 7) (a >>> (d-7)) (0x54 >>> (7-d))=true by
    exact Bool.false_ne_true (m.symm.trans this)
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,Plan.Packed.ones_bit]
  by_cases hi : i<min d 7
  · rw [decide_eq_true hi,Bool.and_true,Bool.and_true,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,h _ (by omega),hit _ (by omega)]
    congr 1
    omega
  simp [hi]

private def both := Plan.Packed.join 1 27 Countdown.header guard

private theorem early : ∀ i : Fin 24, miss (evolve both i.val) (36-i.val) := by
  unfold miss;decide +kernel

private theorem late : ∀ i : Fin 10, miss (evolve (Countdown.phase 2) i.val) (12-i.val) := by
  unfold miss;decide +kernel

theorem phase_tail (h : Loaded x (1-↑(tick n)) q u) (endState : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q) (i : Nat) (hi : i<32*n+3) :
    Has (run x (12*i)) (edge (1-↑(tick n)) i) 27 (Countdown.phase i) := by
  rcases gap with eq | later
  · exact h.extended endState _ eq i hi
  exact h.trace i (by omega)

private theorem close (h : Loaded x (1-↑(tick n)) q u) (endState : Square.finish u q=2)
    (gap : beats u q=32*n ∨ 32*n+3≤beats u q)
    (lo : tick n≤t+36) (hi : t+3≤tick n) : ¬Flag (run x t) (-6) := by
  unfold tick at lo hi
  by_cases k : t<384*n+24
  · have start := h.trace (32*n+0) (by omega)
    rw [Countdown.cycle,Countdown.phase,Nat.add_zero] at start
    have u := start.append (h.safe (32*n) (by omega))
    let i := t-384*n
    have a : i<24 := by unfold i;omega
    have v := u.after (m:=36-i) i (by omega)
    rw [←run_add,show 12*(32*n)+i=t by unfold i;omega,
      show edge (1-↑(tick n)) (32*n)+i=1-↑(36-i:Nat) by unfold edge tick;omega] at v
    exact miss_ok v (early ⟨i,a⟩)
  have start := phase_tail h endState gap (32*n+2) (by omega)
  rw [Countdown.cycle] at start
  let i := t-(384*n+24)
  have a : i<10 := by unfold i;omega
  have v := start.after (m:=12-i) i (by omega)
  rw [←run_add,show 12*(32*n+2)+i=t by unfold i;omega,
    show edge (1-↑(tick n)) (32*n+2)+i=1-↑(12-i:Nat) by unfold edge tick;omega] at v
  exact miss_ok v (late ⟨i,a⟩)

theorem quiet_until (h : Loaded x (1-↑(tick n)) q u) (s : Space u)
    (endState : Square.finish u q=2) (gap : beats u q=32*n ∨ 32*n+3≤beats u q)
    (hi : t+3≤tick n) : ¬Flag (run x t) (-6) := by
  by_cases lo : tick n≤t+36
  · exact close h endState gap lo hi
  exact far h.program s (by unfold tick;omega) (by omega)

end Rule30.ClockLatch

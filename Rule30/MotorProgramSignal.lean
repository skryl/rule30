import Rule30.MotorProgramOrbit

/-! Follow the motor after the frame fails. The 49th pass is still
eastbound on every input. The next decision starts a westbound marker
precisely when the computed bit is set. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
open Plan.Packed

variable {m : Mask} {n z w k : Nat} {x : Row}

theorem Fits.pending (h : Fits m (223+12*k) z w) (e : quiet z k=true) :
    live w k := by
  induction k generalizing z w with
  | zero => intro i hi;omega
  | succ k ih =>
    rw [quiet,Bool.and_eq_true,beq_iff_eq] at e
    have low : w%128=124 := h.uniform (by omega) e.1
    rintro (_|i) lt
    · change ¬trigger w=true
      exact fun hit => by unfold trigger at hit;simp only [decide_eq_true_eq] at hit;omega
    · exact ih ((h.trim (k:=223+12*k+12) (by omega)).advance) e.2 i (by omega)

private theorem word_add (w k n : Nat) :
    word w (k+n)=word (word w k) n := by
  induction k generalizing w with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add];exact ih (advance w)

def lastWord (m : Mask) (j : Input) (u : Nat) := word (load (saved m j u)) 13

theorem following (m : Mask) (j : Input) (u : Nat) :
    live (load (saved m j u)) 13 := by
  have a := stored m j u
  have p := a.pending (k:=12) (certificate j).passes
  have e := a.travel (k:=12) (n:=223)
  have low := e.block (by decide) (certificate j).low48
  rw [target_bit] at low
  intro k hk
  by_cases l : k<12
  · exact p k l
  rw [show k=12 by omega]
  intro hit
  change trigger (word (load (saved m j u)) 12)=true at hit
  unfold trigger at hit
  rw [decide_eq_true_eq] at hit
  simp only [Nat.shiftRight_zero] at low
  split at low <;> omega

theorem live49 (m : Mask) (j : Input) (u : Nat) :
    live (load (input m j u)) 49 := by
  obtain ⟨h,p⟩ := schedule (runs18 m j u)
  intro k hk
  by_cases l : k<36
  · exact p k l
  rw [show k=2*18+(k-36) by omega,word_add,h]
  exact following m j u (k-36) (by omega)

theorem incoming (m : Mask) (j : Input) (u : Nat) :
    Ready (run (launch m j u) 539) 68 (lastWord m j u) := by
  have e := ((prepared 19 _).passes (by decide) (live49 m j u)).1
  rw [show (49:Nat)=2*18+13 by decide,word_add,(schedule (runs18 m j u)).1] at e
  exact e

theorem final_bits (m : Mask) (j : Input) (u : Nat) :
    Fits m 211 (terminal (reset j)) (lastWord m j u) := by
  have e := (stored m j u).travel (k:=12) (n:=223)
  rw [lastWord,show (13:Nat)=12+1 by decide,word_add]
  exact (e.trim (k:=211+12) (by decide)).advance

theorem final_prefix (m : Mask) (j : Input) (u : Nat) :
    lastWord m j u % 128 = if answer m j then 83 else 86 := by
  have h := (final_bits m j u).block (by decide) (certificate j).low49
  rw [target_bit] at h
  split <;> rename_i e <;> simp [e] at h <;> exact h

/-- The final pass's actual direction cell. -/
theorem decision (m : Mask) (j : Input) (u : Nat) :
    run (launch m j u) 550 95 = answer m j := by
  have p := (incoming m j u).decision
  rw [←run_add] at p
  have e := final_prefix m j u
  have r : trigger (lastWord m j u)=answer m j := by
    cases h : answer m j <;> rw [h] at e <;> simp only [Bool.false_eq_true,↓reduceIte] at e
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  exact p.trans r

/-- Each time in the remaining cone has its own width. -/
def Spans (m : Mask) (n z : Nat) (x : Row) :=
  ∀ i < 2*n+1, bit 256 z i m.val = x (↑i-↑n)

private theorem Spans.tick (h : Spans m (n+1) z x) :
    Spans m n (update 256 z) (step x) := by
  intro i hi
  rw [update_bit,h _ (by omega),h _ (by omega),h _ (by omega),step]
  congr 2 <;> omega

theorem Spans.column (h : Spans m n z x) (le : k≤n) :
    bit 256 (samples z n) k m.val=run x k 0 := by
  induction k generalizing n z x with
  | zero =>
    cases n with
    | zero =>
      have a := h 0 (by decide)
      simpa [samples,bit,Nat.testBit_and,m.isLt,run] using a
    | succ n =>
      rw [samples,join_left m.isLt (by omega)]
      simpa [bit,Nat.testBit_shiftRight,run] using h (n+1) (by omega)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [samples,join_right (by omega),Nat.add_sub_cancel,ih h.tick (by omega),
        show k+1=1+k by omega,run_add]
      rfl

theorem covers (h : Fits m 211 z w) (r : Ready x 68 w) :
    Spans m 308 (cone z) x := by
  intro i hi
  rw [cone,show (↑(308:Nat):Int)=308 by rfl]
  by_cases l : i<406
  · rw [join_left m.isLt l,solid_bit m l,left,pack_bit,decide_eq_true l,Bool.true_and]
    have q := prepared 68 0
    by_cases a : i<376
    · rw [q.head.rail _ (by omega),r.head.rail _ (by omega)]
    rw [show (↑i:Int)-308=68+↑(i-376:Nat) by omega,
      ←q.head.word _ (by omega),←r.head.word _ (by omega)]
  rw [join_right (by omega),h _ (by omega),
    show (↑i:Int)-308=68+30+↑(i-406:Nat) by omega,r.data]

theorem trace (m : Mask) (j : Input) (u : Nat) (k : Nat) (le : k≤308) :
    run (run (launch m j u) 539) k 0 =
      (if answer m j then highTrace else lowTrace).testBit k := by
  have h := covers (final_bits m j u) (incoming m j u)
  rw [←h.column le,(certificate j).column,paint_bit m (by omega),target_bit]

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program

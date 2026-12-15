import Rule30.TwoFeedbackInput
import Rule30.Plan.ShortAlarm

/-!
A stationary detector can distinguish the end of a clock tape at
arbitrary distance. No condition on the data to its right is needed
before exhaustion. A neighboring equal pair in the clock tape
survives for the short interval until the next turn.
-/
namespace Rule30.Two.Feedback.Wall
open Recurrent Recurrent.Line Packet Plan.Packed Routing.Op Plan.ShortAlarm

def stripe : Row := fun i => decide (i%2=1)

theorem adjacent (i : Int) : stripe i ≠ stripe (i+1) := by
  intro h
  have e := Bool.eq_iff_iff.mp h
  simp only [stripe,decide_eq_true_eq] at e
  omega

def Seen (r : Row) (c : Int) := ∀ i : Int, c-64≤i → i<c → r i=stripe i

private def alt (a : Nat) : Nat → Nat
  | 0 => a ^^^ (a >>> 1)
  | n+1 => (a ^^^ (a >>> 1)) &&& (alt a n >>> 1)

private theorem contiguous (a : Nat) (n j : Nat)
    (h : ∀ i : Nat, j≤i → i≤j+n → a.testBit i≠a.testBit (i+1)) :
    (alt a n).testBit j=true := by
  induction n generalizing j with
  | zero =>
    rw [alt,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm 1]
    have v := h j (by omega) (by omega)
    cases e : a.testBit j <;> cases f : a.testBit (j+1) <;> simp_all
  | succ n ih =>
    rw [alt,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.add_comm 1,ih (j+1) (fun i l u => h i (by omega) (by omega)),Bool.and_true]
    have v := h j (by omega) (by omega)
    cases e : a.testBit j <;> cases f : a.testBit (j+1) <;> simp_all

private theorem runs : alt (prior 661) 10 &&& ones 12548=0 := by decide +kernel

private theorem pair (j : Int) (u : j≤ -12) :
    ∃ i, j≤i ∧ i≤j+10 ∧ EqualPair ground i := by
  by_cases l : -12559≤j
  · apply Classical.byContradiction
    intro h
    have f : Has ground (-12559) 12559 (prior 661) :=
      before (fun _ _ => rfl) 661 (by decide)
    let k := (j+12559).toNat
    have b : k<12548 := by unfold k;omega
    have z := congrArg (fun a : Nat => a.testBit k) runs
    have v : (alt (prior 661) 10).testBit k=true := by
      apply contiguous
      intro i lo hi e
      rw [f i (by omega),f (i+1) (by omega)] at e
      apply h
      unfold k at *
      exact ⟨-12559+i,by omega,by omega,by simpa [EqualPair,Int.add_assoc] using e⟩
    simp [Nat.testBit_and,b,v] at z
  · obtain ⟨i,lo,hi,a⟩ := pair (j+12238) (by omega)
    refine ⟨i-12238,by omega,by omega,?_⟩
    rw [EqualPair,periodic i (by omega),show i-12238+1=i+1-12238 by omega,
      periodic _ (by omega)]
    exact a
termination_by (-j).toNat
decreasing_by omega

private theorem many {r y : Row} {k : Nat} (a : LeftEq r (Line.clock k y))
    (l : 5≤k) {t : Nat} (b : t<13) : ¬Seen (run r t) (-6*k) := by
  intro h
  obtain ⟨i,lo,hi,p⟩ := pair (-6*k-60) (by omega)
  have d : EqualPair r i := by
    rw [EqualPair,a _ (by omega),a _ (by omega),command_word k y _ (by omega) (by omega),
      command_word k y _ (by omega) (by omega)]
    exact p
  obtain ⟨j,s,u,v⟩ := Plan.ShortAlarm.advance d t
  rw [EqualPair,h _ (by omega) (by omega),h _ (by omega) (by omega)] at v
  exact adjacent j v

private theorem stripe_bits (i : Nat) (l : i<64) :
    Nat.testBit 0xaaaaaaaaaaaaaaaa i=stripe i := by
  have p : ∀ j : Fin 64, Nat.testBit 0xaaaaaaaaaaaaaaaa j.val=stripe j.val := by decide +kernel
  exact p ⟨i,l⟩

theorem agrees {n a b : Nat} (h : ∀ i, i<n → a.testBit i=b.testBit i) : agree n a b=true := by
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<n
  · simp [Nat.testBit_and,l,h i l]
  · simp [Nat.testBit_and,l]

private def compare (k t u : Nat) :=
  let d := 13*k-t
  agree d (evolve (join 1 (19*k) (prior k) u) t) (0xaaaaaaaaaaaaaaaa >>> (64-d))

set_option maxHeartbeats 4000000 in
private theorem first (t : Fin 13) (u : Fin 64) : compare 1 t.val u.val=false := by
  decide +revert +kernel

private theorem few (k : Fin 3) (t : Fin 13) : compare (k.val+2) t.val 0=false := by
  decide +revert +kernel

private theorem short {r y : Row} {k : Nat} (a : LeftEq r (Line.clock k y))
    (p : 0<k) (l : k≤4) {t : Nat} (b : t<13) : ¬Seen (run r t) (-6*k) := by
  intro h
  let f := fun i : Nat => r (-19*k+↑(19*k:Nat)+i)
  let n := if k=1 then 6 else 0
  let u := pack f n
  have q : compare k t u=false := by
    by_cases e : k=1
    · subst k
      exact first ⟨t,b⟩ ⟨u,pack_lt f 6⟩
    have g : u=0 := by unfold u n;rw [if_neg e];rfl
    rw [g]
    have v := few ⟨k-2,by omega⟩ ⟨t,b⟩
    change compare (k-2+2) t 0=false at v
    rwa [show k-2+2=k by omega] at v
  have x : Has r (-19*k) (19*k) (prior k) := by
    intro i hi
    rw [a _ (by omega),command_word k y _ (by omega) (by omega),
      before (x:=ground) (fun _ _ => rfl) k (by omega) i hi]
  have z : Has r (-19*k+↑(19*k:Nat)) n u := by
    intro i hi
    simp [u,pack_bit,hi,f]
  have m := (x.append z).after (m:=13*k-t) t (by unfold n;split <;> omega)
  have g : compare k t u=true := by
    apply agrees
    intro i hi
    rw [m i hi,h _ (by omega) (by omega),Nat.testBit_shiftRight,stripe_bits _ (by omega)]
    unfold stripe
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  simp [q] at g

theorem turn_quiet {r y : Row} {k t : Nat} (a : LeftEq r (Line.clock k y))
    (p : 0<k) (b : t<13) : ¬Seen (run r t) (-6*k) := by
  by_cases l : k≤4
  · exact short a p l b
  exact many a (by omega) b

theorem quiet {r y : Row} {k t : Nat} (a : LeftEq r (Line.clock k y)) (b : t<13*k) :
    ¬Seen (run r t) (-6*k) := by
  let n := t/13
  let m := k-n
  have h : k=n+m := by unfold m n;omega
  rw [h,clock_add] at a
  intro e
  apply turn_quiet (clock_read a) (by unfold m n;omega) (show t%13<13 by omega)
  intro i lo hi
  unfold frame
  rw [translate,← run_add,show 13*n+t%13=t by unfold n;omega,e _ (by omega) (by omega)]
  unfold stripe
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

end Rule30.Two.Feedback.Wall

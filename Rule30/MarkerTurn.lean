import Rule30.MarkerTrain

/-!
A 23-bit packet behind the carrier can reverse it at arbitrarily
late times. Additional packet bits can specify any finite continuation
of the return program. The rest of the row behind the packet is free.
-/
namespace Rule30.Marker
open Motion Center Center.Reverse Center.Cycle Center.Masks
open ReturnMemory (In Out reverseAt)
open RightMemory (Ready col)
open FastReturn (Agree)

def packet (v : Tape) (i : Nat) := reverseAt v (5+i)

theorem agree (u v : Tape) : Agree (reverseAt u) (reverseAt v) 28 := by
  have e : Agree u v 0 := by intro i hi;omega
  exact ((e.code_of ReturnMemory.back).place_of ReturnMemory.join).code_of ReturnMemory.turn

set_option maxRecDepth 12000 in
private theorem patch : ∀ i : Fin 28, reverseAt (fun _ => false) i.val =
    if i.val<5 then col i.val 0 else (0x3ec0f4:Nat).testBit (i.val-5) := by decide +kernel

theorem lead (v : Tape) (i : Nat) (hi : i<5) : reverseAt v i=col i 0 := by
  rw [agree v (fun _ => false) i (by omega)]
  simpa only [if_pos hi] using patch ⟨i,by omega⟩

theorem packed (v : Tape) (i : Nat) (hi : i<23) : packet v i=(0x3ec0f4:Nat).testBit i := by
  rw [packet,agree v (fun _ => false) (5+i) (by omega)]
  have e := patch ⟨5+i,by omega⟩
  simpa [show ¬5+i<5 by omega,show 5+i-5=i by omega] using e

variable {x y z : Row} {j : Int} {k w : Nat} {b : Bool} {v : Tape}

theorem Same.word_eq (s : Same x y j) (i : Int) (hi : j<i) (n : Nat) :
    word x i n=word y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [word,word,s _ hi,ih _ (by omega)]

theorem out (h : Ready y j b) : Out y j b := by
  have m := (RightMemory.ready.mp h).2
  rw [Out,Member,ReturnMemory.outgoing]
  rw [RightMemory.Window] at m
  cases b
  · simp only [Bool.false_eq_true,if_false] at m ⊢
    have e : (word y (j+1) 13)%16=word y (j+1) 4 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show 16=2^4 by decide,Nat.testBit_mod_two_pow]
      by_cases lt : i<4
      · rw [decide_eq_true lt,Bool.true_and,word_bit _ _ lt,word_bit _ _ (by omega)]
      rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [repeat_bit,e,decide_eq_true (show word y (j+1) 13<16*2^9 from short _ _ 13),
      Bool.true_and]
    rcases m with e|e|e <;> rw [e] <;> decide
  simp only [if_true] at m ⊢
  rw [m];decide +kernel

def replace (x : Row) (j : Int) (v : Tape) : Row :=
  fun i => if i≤j then v (j-i).toNat else x i

theorem installed (x : Row) (j : Int) (v : Tape) : Left (replace x j v) j v := by
  intro n
  rw [replace,if_pos (by omega)]
  congr 1
  omega

theorem unchanged (x : Row) (j : Int) (v : Tape) : Same (replace x j v) x j := by
  intro i hi
  rw [replace,if_neg (by omega)]

structure Contact (x : Row) (k : Nat) (b : Bool) (w : Nat) (v : Tape) : Prop where
  track : ∃ y, Ready y 0 b ∧ Same x y (launch k)
  loaded : Payload x k (23+w) (packet v)

structure Capture (x : Row) (j : Int) (b : Bool) (w : Nat) (v : Tape) : Prop where
  extension : ∃ z, Left z j v ∧ In z j b ∧ Same x z (j-w)

theorem Capture.incoming (h : Capture x j b w v) : In x j b := by
  obtain ⟨z,_,p,q⟩ := h.extension
  rw [In,Member,q.word_eq _ (by omega)]
  exact p

theorem Contact.first_hit (c : Contact x k b w v) (sync : 101∣k) :
    seen x (10*k) ∧ ∀ t : Nat, t<10*k → ¬seen x t := by
  obtain ⟨y,h,s⟩ := c.track
  refine ⟨first h s ?_,silent h s⟩
  have e := c.loaded 0 (by omega)
  rw [Int.natCast_zero,Int.sub_zero,packed _ _ (by decide)] at e
  have a : y (launch k)=true := by
    rw [show launch k=0-↑(9*k+5:Nat) by unfold launch;omega,h.1]
    have u := Nat.mod_eq_zero_of_dvd sync
    rw [mod_col,show (9*k+5)%101=5 by omega]
    rfl
  rw [a,e]
  decide

theorem capture (h : Ready y 0 b) (s : Same x y (launch k))
    (packet_at : ∀ i : Nat, i<23+w → run x (10*k) (↑k-5-i)=packet v i) :
    Capture (run x (10*k+20)) (k-8) (!b) w v := by
  let u := run x (10*k)
  let z := replace u k (reverseAt v)
  have at_time := s.later (10*k)
  have prefixEq (i : Nat) (hi : i<5) : u (↑k-i)=col i 0 := by
    unfold u
    rw [at_time _ (by unfold launch;omega)]
    simpa only [run,Int.zero_add] using (h.travel k).1 i
  have common : Same u z (k-28-w) := by
    intro i hi
    by_cases right : k<i
    · exact (unchanged u k _ i right).symm
    let n := ((k:Int)-i).toNat
    have e : (k:Int)-n=i := by unfold n;omega
    change u i=replace u k _ i
    rw [replace,if_pos (by omega)]
    change u i=reverseAt v n
    by_cases near : n<5
    · rw [lead _ _ near,←prefixEq _ near,e]
    have p := packet_at (n-5) (by omega)
    rw [packet,show 5+(n-5)=n by omega,show (k:Int)-5-↑(n-5:Nat)=i by omega] at p
    exact p
  have a : Out z k b := by
    rw [Out,Member,(unchanged u k _).word_eq _ (by omega)]
    unfold u
    rw [at_time.word_eq _ (by unfold launch;omega)]
    have e := out (h.travel k)
    rw [Int.zero_add] at e
    exact e
  obtain ⟨l,r⟩ := a.bend (installed _ _ _)
  rw [run_add]
  refine ⟨run z 20,l,r,?_⟩
  rw [show (k:Int)-8-w=k-28-w+↑(20:Nat) by omega]
  exact common.later 20

theorem Contact.turn (c : Contact x k b w v) (sync : spacing (23+w)∣k) :
    Capture (run x (10*k+20)) (k-8) (!b) w v := by
  obtain ⟨y,h,s⟩ := c.track
  exact capture h s (returns h s sync c.loaded)

end Rule30.Marker

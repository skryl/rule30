import Rule30.Quad.DuplexMachine

/-! The two absolute tails are common to all finite programs and
both initial commands. The unused stock takes XOR with zero. -/
namespace Rule30.Quad.Duplex
open Ruler Glider
open Glider.Courier (Below)

theorem fixed_left (q : Bool) (w : List Op) :
    Below (initial q w) (wall 0) (-2779*(↑w.length+1)) := by
  have a (j : Int) (p : List Op) :
      Below (prepare j p) (wall j) (j-2779*(↑p.length+1)) := by
    induction p generalizing j with
    | nil => simpa [prepare] using stockBelow j
    | cons g gs ih =>
      have h : Machine (prepare j (g::gs)) j false false (g::gs) :=
        ⟨dummy _ _ _ _,fun _ _ => rfl⟩
      rw [List.length_cons]
      apply wall_back
      intro i hi
      exact (h.next.ready i (by omega)).trans (ih _ i hi)
  intro i hi
  exact ((start q w).ready i (by omega)).trans (a 0 w i (by omega))

theorem fixed_right (q : Bool) (w : List Op) (i : Int) (hi : 19<i) :
    initial q w i=false := by
  rw [initial,if_neg (by omega)]
  have e : header (base false) q < 2^20 := by cases q <;> decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem fixed (q : Bool) (w : List Op) : Wave.Fixed (initial q w) 19 1 := by
  intro i hi
  rw [Courier.tick,fixed_right _ _ _ hi,fixed_right _ _ _ (by omega),
    fixed_right _ _ _ (by omega)]
  rfl

theorem instr_idle (w : List Op) (n : Nat) (e : w.length≤n) : instr w n=idle := by
  rw [instr,List.drop_eq_nil_of_le e]
  rfl

theorem settled (q : Bool) (w : List Op) (n : Nat) (e : w.length≤n) :
    cue w q n=cue w q w.length := by
  induction e with
  | refl => rfl
  | @step n le ih =>
    have h : w.length≤n := le
    rw [cue,instr_idle _ _ h,ih]
    cases cue w q w.length <;> rfl

theorem output (q : Bool) (w : List Op) (n : Nat) :
    run (initial q w) (22*n+11) (11-14*↑n)=cue w q n := by
  have a := ((start q w).run n).wait.active.bits.1
  rw [←add,frame,show cursor 0 n+↑(22*n+11:Nat)=11-14*↑n by unfold cursor;omega] at a
  exact a

theorem forever (q : Bool) (w : List Op) (n : Nat) (e : w.length≤n) :
    run (initial q w) (22*n+11) (11-14*↑n)=cue w q w.length :=
  (output q w n).trans (settled q w n e)

end Rule30.Quad.Duplex

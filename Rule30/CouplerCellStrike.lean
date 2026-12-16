import Rule30.CouplerCellPins

/-! A delayed sufficient test on the reloaded ten-cell program. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}

set_option exponentiation.threshold 1200000 in
set_option maxHeartbeats 8000000 in
theorem strike : Maps 22 15 0x4b8a 10 0x2fe := by decide +kernel

theorem delayed (h : Loaded x a) (s : Sleep x a k)
    (p : word (run x (22*k+22)) a 15=0x4b8a) :
    FirstLow x a (2*k+5) ∧ run x (22*k) (a+10)=true := by
  have f := before (armed h) (k:=2*k+2) (fun _ z => protectedTime h s (by omega))
  rw [show 11*(2*k+2)=22*k+22 by omega] at f
  have y := (transfer (by decide) (by decide) (by decide) strike f.1.1 p).2
  rw [←run_add,show 22*k+22+22=11*(2*k+4) by omega] at y
  have w : ∀j<2*k+5,¬Low x a j := by
    intro j b
    by_cases m : j<2*k+4
    · exact protectedTime h s m
    have q := word_bit (run x (11*(2*k+4))) a (show 3<10 by decide)
    rw [y] at q
    rw [show j=2*k+4 by omega,Low]
    exact fun v => Bool.false_ne_true (q.trans v).symm
  have n : Low x a (2*k+5) := by
    rw [show 2*k+5=2*k+3+2 by omega,Lead.warning (armed h) w,Lead.Warning]
    generalize e : run x (11*(2*k+3+1))=r
    change word (run x (11*(2*k+3+1))) a 10=0x2fe at y
    rw [e] at y
    have c := crop r a 10
    rw [y] at c
    have z := short r a 11
    change word r a 11%1024=0x2fe at c
    change word r a 11<2048 at z
    unfold Lead.late;omega
  refine ⟨⟨n,w⟩,?_⟩
  cases z : run x (22*k) (a+10) with
  | true => rfl
  | false =>
    have b : Sleep x a (k+1) := by
      intro j l
      by_cases e : j=k
      · subst j;exact z
      exact s j (by omega)
    exact False.elim (protectedTime h b (by omega) n)

theorem changed (a i : Int) (e : i≠a+200) :
    board a (far true) i=board a (far false) i := by
  rw [board,board,Compact.read,Compact.read,flip]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

theorem solePin (a : Int) (u : Bool) : board a (far u) (a+200)=u := by
  rw [board,Compact.read,if_neg (by omega),show (a+200-a).toNat=200 by omega]
  cases u <;> decide +kernel

theorem cutoff (a : Int) (u : Bool) (e : a+200<i) :
    board a (far u) i=false := by
  rw [board,Compact.read,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  have g : ∀b,far b<2^201 := by decide +kernel
  exact Nat.lt_of_lt_of_le (g u) (Nat.pow_le_pow_right (by decide) (by omega))

theorem active (a : Int) (u : Bool) :
    FirstLow (board a (far u)) a (2*count u+5) ∧
    run (board a (far u)) (22*count u) (a+10)=true :=
  delayed (load (real u).1) (long u).1 (long u).2

theorem receive (u : Bool) (r : i+14≤a) (l : (2-a+i)%13=1) :
    ∃t : Nat,↑t=22*↑(count u)+2*(a-i)+62 ∧
    First (board a (far u)) i t ∧ live (run (board a (far u)) t) i := by
  obtain ⟨t,d,y⟩ := timed (armed (load (real u).1)) r l (active a u).1
  exact ⟨t,by omega,y⟩

end Rule30.Coupler.Wicket.Cell

import Rule30.SuccinctWestCubeRollStep

/-! A period of 137216 physical ticks consists of sixteen sections
of 8576 ticks. After a section the sixteen assignment lanes advance
to their successors. -/
namespace Rule30.Succinct.West.Wave.Cube.Roll
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4100000
attribute [local irreducible] Rule30.run

variable {x : Row} {o : Int} {z j : Nat}

theorem rounds_step (a n : Nat) : rounds a (n+1)=rounds (wind a 67) n := by
  rw [rounds]
  cases wind a 67 <;> rfl

theorem spin (h : At x o 0 z j) (b : j<256) (n : Nat) :
    At (run x (536*n)) (o+↑(536*n:Nat)) 0 (rounds z n) j := by
  induction n generalizing x o z with
  | zero => simpa only [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,rounds] using h
  | succ n ih =>
    have q := ih (lap h b)
    rw [←run_add,show o+536+↑(536*n:Nat)=o+↑(536*(n+1):Nat) by omega,
      show 536+536*n=536*(n+1) by omega,←rounds_step] at q
    exact q

theorem sectionStep (h : At x o 0 bundle j) (b : j<256) :
    At (run x 8576) (o+8576) 0 bundle ((j+16)%256) := by
  have q := spin h b 16
  rw [returned] at q
  refine ⟨fun i l => ?_,q.2⟩
  exact (reindex ⟨i,l⟩ ⟨j,b⟩).symm.trans (q.1 _ l)

theorem bridge (h : At x o 0 bundle j) (b : j<256) (n : Nat) :
    At (run x (8576*n)) (o+↑(8576*n:Nat)) 0 bundle ((j+16*n)%256) := by
  induction n generalizing x o j with
  | zero => simpa [Rule30.run,Nat.mod_eq_of_lt b] using h
  | succ n ih =>
    have q := ih (sectionStep h b) (by omega)
    rw [←run_add,show o+8576+↑(8576*n:Nat)=o+↑(8576*(n+1):Nat) by omega,
      show 8576+8576*n=8576*(n+1) by omega,
      show ((j+16)%256+16*n)%256=(j+16*(n+1))%256 by omega] at q
    exact q

theorem cruise (h : At x o 0 bundle j) (b : j<256) (k : Nat) :
    At (run x (137216*k)) (o+↑(137216*k:Nat)) 0 bundle j := by
  have q := bridge h b (16*k)
  rw [show (j+16*(16*k))%256=j by omega,show 8576*(16*k)=137216*k by omega] at q
  exact q

end Rule30.Succinct.West.Wave.Cube.Roll

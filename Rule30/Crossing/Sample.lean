import Rule30.Crossing.Lanes
import Rule30.Packet

/-!
A fully checked sample. At tick 4104 the output bit at site 4080
determines the control at tick 4108 at site 4084. The active receiver
then flips its low bit at tick 4112 at site 4088.
-/
namespace Rule30.PhaseReader
open MovingCounter Packet Plan.Packed

private def periodicWord : Nat → Nat
  | 0 => 7
  | n+1 => join 1 (4*2^n) (periodicWord n) (periodicWord n)

private theorem tail (n k : Nat) (positive : 0 < k) :
    Has (seed true) (4*k) (4*2^n) (periodicWord n) := by
  induction n generalizing k with
  | zero =>
    intro i hi
    have ne : (4:Int)*k + i ≠ 0 := by omega
    have eq : ((4:Int)*k+i)%4 = i := by change i < 4 at hi; omega
    simp only [seed,if_neg ne,bg,background,eq]
    change i < 4 at hi
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with h|h|h|h <;> subst i <;> rfl
  | succ n ih =>
    have h := ih (k+(2^n:Nat)) (Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _))
    rw [show (4:Int)*↑(k+2^n)=4*k+↑(4*2^n:Nat) by omega] at h
    rw [periodicWord, show 4*2^(n+1)=4*2^n+4*2^n by rw [Nat.pow_succ];omega]
    exact (ih k positive).append h

private def start := join 1 40 0x7776777777 (periodicWord 11)

private theorem packedSeed : Has (seed true) (-24) 8232 start := by
  have tab : ∀ i : Fin 40, (0x7776777777:Nat).testBit i.val = seed true (-24+i.val) := by
    decide +kernel
  have left : Has (seed true) (-24) 40 0x7776777777 := fun i hi => tab ⟨i,hi⟩
  exact left.append (tail 11 4 (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem packedCheck : agree 25 (evolve start 4096) 0x777776 = true := by
  decide +kernel

theorem example_site : site 9 = -24 := by
  have s := packedSeed.after (m:=25) 4096 (by decide)
  have a := s.replace (Nat.le_refl _) packedCheck
  have tab : ∀ i : Fin 25, (0x777776:Nat).testBit i.val =
      if i.val = 0 then false else seed true (-24+i.val) := by decide +kernel
  refine Rightmost.unique (clock 9) ?_
  constructor
  · have z := a 0 (by decide)
    exact fun eq => (show (0x777776:Nat).testBit 0 ≠ seed true (-24) by decide) (z.trans eq)
  · intro j hj
    by_cases pos : 0 < j
    · rw [(persistent active _).2 j pos,span,cycles,active.2 _ pos]
    let i : Fin 25 := ⟨(j+24).toNat, by omega⟩
    have hi : ↑i.val = j+24 := by unfold i; simp; omega
    have z := tab i
    rw [if_neg (by omega),hi,show -24+(j+24)=j by omega, a i.val i.isLt] at z
    rw [hi,show (-(24:Int))+↑(4096:Nat)+(j+24) = j + ↑(span 9) by
      rw [show span 9 = 4096 by decide]; omega] at z
    exact z

theorem example_length : length 9 = 24 := by have h := length_site 9; rw [example_site] at h; omega
private theorem digit_of_length (n : Nat) (h : length n = 24) : digit n = 0 := by
  unfold digit count
  omega

theorem example_digit : digit 9 = 0 := digit_of_length 9 example_length

theorem example_feedback :
    run (seed true) 4104 4080 = false ∧
    run (seed true) 4108 4084 = false ∧
    run (seed true) 4112 4088 = true ∧
    run (edit (run (seed true) 4104) 4080 true) 4 4084 = true ∧
    run (edit (run (seed true) 4104) 4080 true) 8 4088 = false := by
  have h : 23 ≤ length 9 := by rw [example_length]; decide
  have t : early 9 = 4104 := by rw [early,example_site] <;> decide
  have k : count 9 = 3 := by rw [count,example_length]
  have lo := (early_read 9 h).2
  rw [t,example_site] at lo
  have h₀ := hit 9
  rw [example_digit] at h₀
  have c := (mode_hit h₀).mode
  have o := (changed 9 example_digit).low
  rw [k] at c o
  obtain ⟨cmd,reg⟩ := reprogram 9 h example_digit
  have eq : revised 9 = atSite (run (edit (run (seed true) 4104) 4080 true) 4) 4090 := by
    have cut : edit (front (seed true) (early 9)) (site 9) true =
        atSite (edit (run (seed true) 4104) 4080 true) 4104 := by
      rw [t,example_site]
      funext i
      simp [front,atSite,edit,show i+(4104:Int)=4080 ↔ i = -24 by omega,Int.add_comm]
    funext i
    unfold revised
    rw [cut,finish,t,k,front,shift,atSite]
    rw [show span 9 = 4096 by decide]
    rw [show (4104:Int)+(i-6*↑(3:Nat)+↑(4096+4*3-4104:Nat)) = 4090+i by omega]
  have low := cmd.mode
  have out := reg.low
  rw [eq] at low out
  rw [turn,shift, ← run_add] at out
  exact ⟨lo,c,o,low,out⟩

end Rule30.PhaseReader

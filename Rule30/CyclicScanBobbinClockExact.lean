import Rule30.CyclicScanBobbinClockLogic
import Rule30.CyclicScanBobbinCircuitTiming

/-! The active branch returns every 850 commands from relative command 1800 onward. Deleting just the resulting high site causes first extinction at relative command 3620. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clock42
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

open Circuit (consumed spent literal)

theorem rawPeriod (n k : Nat) :
    line source (seed n) ((seed n).length+(1190*n+850)+k)=
      line source (seed n) ((seed n).length+k) := by
  have h := lap n 0
  have e : stamp (seed n) 1=(seed n).length := by rw [consumed,spent,Nat.add_zero]
  change stamp (seed n) 8=stamp (seed n) 1+(1190*n+850) at h
  rw [e] at h
  have f : line source (seed n) (stamp (seed n) 8)=line source (seed n) (stamp (seed n) 1) :=
    (advanced n 1 0).trans (advanced n 0 0).symm
  rw [h,e] at f
  apply Circuit.follows _ f
  apply Fin.ext
  change ((seed n).length+(1190*n+850))%5=(seed n).length%5
  omega

set_option maxRecDepth 12000

theorem live (k : Nat) :
    line source (literal (contact true)) (2650+k)=line source (literal (contact true)) (1800+k) := by
  rw [started]
  have a : (literal (seed 0)).length=1800 := by rw [Circuit.literalWidth];rfl
  rw [show 2650+k=(literal (seed 0)).length+(850+k) by omega,←a,
    Circuit.literalFuture,Circuit.literalFuture,←Nat.add_assoc]
  exact rawPeriod 0 k

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem elapsed : spent ⟨0,(tip 0).tail⟩ 28=1819 := by decide +kernel

theorem last : children (turns ⟨0,(tip 0).tail⟩ 28).ones=[false] := by decide +kernel

theorem finalBit : line source (literal (contact false)) 3619=[false] := by
  have d : stamp (literal (contact false)) 29=3619 := by
    rw [consumed,Circuit.literalState,muted,elapsed,Circuit.literalWidth]
    rfl
  rw [←d,stamp,produced,exact,Circuit.literalState,muted,last]

theorem off (k : Nat) : line source (literal (contact false)) k=[] ↔ 3620≤k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    have g := blank _ k (3619-k) h
    rw [Nat.add_sub_of_le (by omega),finalBit] at g
    contradiction
  intro h
  have g : line source (literal (contact false)) 3620=[] := by
    rw [show 3620=3619+1 from rfl,HiddenTile.Ivy.Fifo.tick,finalBit]
    rfl
  simpa only [Nat.add_sub_of_le h] using blank _ _ (k-3620) g

theorem timed (b : Bool) (k : Nat) : line source (literal (contact b)) k=[] ↔
    b=false ∧ 3620≤k := by
  cases b
  · rw [off];simp
  refine iff_of_false ?_ (by simp)
  intro h
  have p := (Circuit.literalVerdict _).mp ⟨k,h⟩
  exact Bool.noConfusion ((exhaustion _).mp p)

theorem generated {ι : Type} (g : Circuit.Formula ι) (σ : ι → Bool) (k : Nat) :
    let gs := control g
    line source (Circuit.seed σ gs) (Circuit.launch σ gs+k)=[] ↔
      g.value σ=false ∧ 3620≤k := by
  dsimp only
  rw [Circuit.fromLaunch,controlled,timed]

end Rule30.ForwardLoom.Bobbin.Fifo.Clock42

import Rule30.SuccinctWestPairTape

/-! This binary description includes an exponentially wide stretch
of undisturbed background. The start is derived from the word width.
The same physical row can be specified with two pins at a binary offset.
No hardness result follows from this delay. -/
namespace Rule30.Succinct.West.Wave.Pair
open Dock (alarm)
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] Rule30.run

def delay (n : Nat) (u v : Bool) : Word :=
  .join (tile u v) (.copies (2^n) (tile true true))

theorem sizes (n : Nat) (u v : Bool) :
    (delay n u v).code.length=2*n+381 ∧ (delay n u v).width=8576*(2^n+1) := by
  have p := Word.exponent (tile true true) n
  constructor
  · rw [delay,Word.code,List.length_cons,List.length_cons,List.length_append,p.2,cost,cost]
    omega
  rw [delay,Word.width,p.1,width,width]
  omega

theorem place (n : Nat) (u v : Bool) :
    (boot 0 (delay n u v)).row west eastTail=board (2^n) u v := by
  have a : ∀m : Nat,(List.replicate m [(true,true)]).flatten=
      List.replicate m (true,true) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ];rfl
  have b := (((single true true).repeat (2^n)).join (single u v)).install 0
  rw [a,skipAll _ _ _ (by intro p l;have z := (List.mem_replicate.mp l).2;rw [z];rfl),
    List.length_replicate,Nat.zero_add] at b
  exact b

theorem trigger (n : Nat) (u v : Bool) :
    let w := delay n u v
    let x := (boot 0 w).row west eastTail
    Word.decode w.code=some w ∧
    (alarm.eventually x ↔ (u && v)=false) ∧
    ((u && v)=false → First x (8576*2^n+245)) := by
  dsimp only
  rw [place]
  exact ⟨Word.roundtrip _,nand _ _ _⟩

end Rule30.Succinct.West.Wave.Pair

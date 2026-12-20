import Rule30.LampStopPath

/-!
One raw input at site 246 selects between a turn on pass 44 and
permanent escape. The other cells of both installations are identical.
-/
namespace Rule30.LampStop.Example
open Quick.Seven.Library.Steer.Motor Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def base : Nat :=
  0xe4580833acf70a33694752fa806fbf01027060034e7a10f48fa30f5992564aa28775af03cb59575b

def data (b : Bool) := if b then base ^^^ 2^197 else base
def board (b : Bool) := seed 19 (data b)

private def scan (x : Nat) : Nat → Bool
  | 0 => true
  | n+1 => !trigger x && scan (advance x) n

private theorem traced {x n : Nat} (e : scan x n=true) : live x n := by
  induction n generalizing x with
  | zero => intro k l;omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,Bool.not_eq_true'] at e
    intro k l
    cases k with
    | zero =>
      change ¬trigger x=true
      rw [e.1]
      decide
    | succ k => exact ih e.2 k (by omega)

theorem common (i : Int) : board true i=(board false i ^^ decide (i=246)) := by
  by_cases lo : i<19
  · rw [decide_eq_false (by omega : ¬i=246),Bool.xor_false,board,board,
      (prepared _ _).head.rail _ lo,(prepared _ _).head.rail _ lo]
  by_cases hi : i<49
  · obtain ⟨k,rfl,hk⟩ : ∃ k : Nat, i=19+↑k ∧ k<30 :=
      ⟨(i-19).toNat,by omega,by omega⟩
    rw [decide_eq_false (by omega : ¬(19:Int)+↑k=246),Bool.xor_false,board,board,
      ←(prepared _ _).head.word _ hk,←(prepared _ _).head.word _ hk]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=19+30+↑k := ⟨(i-49).toNat,by omega⟩
  rw [board,board,(prepared _ _).data,(prepared _ _).data]
  simp only [data,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem positive : live (data false) 43 ∧ done (word (data false) 43) ∧ heard (board false) := by
  have l : live (data false) 43 := traced (by decide +kernel)
  have a : done (word (data false) 43) := by unfold done;decide +kernel
  exact ⟨l,a,(exactSignal (prepared _ _) (by decide)).mpr ⟨43,a⟩⟩

theorem negative : live (data true) 44 ∧ ¬heard (board true) := by
  have l : live (data true) 44 := traced (by decide +kernel)
  refine ⟨l,?_⟩
  intro on
  have h := prepared 19 (data true)
  exact (silent (((h.passes (by decide) l).1).east (by decide +kernel))
    (by decide)) (allows h (by decide) on l)

theorem turns :
    run (board false) 484 89=true ∧ run (board true) 484 89=false ∧
    ∀ m<43, trial (board false) 19 m 484 89=false := by
  have a := decision (prepared 19 _) (by decide) positive.1 positive.2.1
  have l := negative.1
  have r := ((prepared 19 _).passes (by decide) (n:=43) (fun i h => l i (by omega))).1
  have off := Bool.eq_false_iff.mpr (l 43 (by decide))
  refine ⟨a.1,?_,a.2⟩
  rw [board,show (484:Nat)=11*43+11 by decide,run_add]
  exact r.decision.trans off

end Rule30.LampStop.Example

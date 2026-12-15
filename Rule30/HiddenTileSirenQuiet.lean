import Rule30.HiddenTileSirenMotion

/-! During the final 93 ticks of recovery the incoming 14-tick
field crosses the detector. This finite check covers the entry. -/
namespace Rule30.HiddenTile.Siren
open Restart (gap edge tone)
open Ruler (frame)
open Curtain

def goal : Nat := 0x2aab605c22d523e58c2ed0af4584eab14188867e43ff46fe6ae2edefab7cdbc56
def start : Nat := 0x54e7baa98174c082671fda367cb93ebe5488dd8f02e706b61edcbb5b6896dbf2

def extend (n p : Nat) := p%2^258+2^258*(if n%2=0 then 341 else 170)

def check : Nat → Nat → Bool
  | 0, p => decide (p%2^258=goal)
  | n+1, p =>
    let z := extend (n+1) p
    decide (z%2^258=p%2^258 ∧ (z >>> 258)%512=tone 99 (541-(n+1)) ∧
      (z >>> (n+1))%2^171≠mark) && check n (tick z)

set_option maxRecDepth 2048
set_option exponentiation.threshold 1024
theorem verified : check 93 start=true := by decide +kernel

theorem target : ∀ i : Fin 258,
    field 0 (-170+↑i.val)=goal.testBit i.val := by decide +kernel

theorem recover {x : Row} {n p : Nat} (h : Track x 99)
    (last : Ready (run x 541)) (l : n≤93) (ok : check n p=true) :
    Strip (frame x (541-n)) (-711) 258 p ∧
    ∀ s, 541-n≤s → s<541 → ¬detector.fires (run x s) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.sub_zero]
    rw [check,decide_eq_true_eq] at ok
    refine ⟨?_,by intro _ _ _;omega⟩
    intro i hi
    rw [frame,show (-711:Int)+↑i+↑(541:Nat)= -170+↑i by omega,
      last _ (by omega),target ⟨i,hi⟩,←ok,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and]
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b,c⟩,e⟩ := ok
    obtain ⟨f,g⟩ := ih (by omega) e
    rw [show 541-n=541-(n+1)+1 by omega] at f
    have w : Strip (frame x (541-(n+1))) (-711+↑(258:Nat)) 9
        ((extend (n+1) p >>> 258)%512) := by
      rw [b]
      exact h _ (by change _≤541;omega)
    have r := Restart.backwards w f
    refine ⟨?_,?_⟩
    · intro i hi
      have z := congrArg (fun v : Nat => v.testBit i) a
      dsimp only at z
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true hi,
        Bool.true_and,Bool.true_and] at z
      exact (r _ (by omega)).trans z
    · intro s lo hi
      by_cases t : 541-n≤s
      · exact g _ t hi
      rw [show s=541-(n+1) by omega,fires]
      intro bad
      have z := Decoy.window r (by omega) (by omega) bad
      rw [show (-170-↑(541-(n+1))- -711:Int).toNat=n+1 by omega] at z
      exact c z

theorem quiet : Quiet (field 0) 99 := by
  intro x h e bad
  obtain ⟨s,l,r,_,f⟩ := bad
  change s<541 at l
  change -5≤(-453:Int)+↑s at r
  exact (recover h e (by decide) verified).2 s (by omega) l f

end Rule30.HiddenTile.Siren

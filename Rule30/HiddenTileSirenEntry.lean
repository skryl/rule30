import Rule30.HiddenTileSirenPhase

/-! Verify all fourteen valid terminal entries. -/
namespace Rule30.HiddenTile.Siren.Entry
open Restart (gap edge tone)
open Ruler (frame)
open Curtain

def extend (n p : Nat) := p%2^267+2^267*(if n%2=1 then 341 else 170)

def check (u : Nat) : Nat → Nat → Bool
  | 0, p => decide (p%2^267=goal u)
  | n+1, p =>
    let z := extend (n+1) p
    decide (z%2^267=p%2^267 ∧ (z >>> 267)%512=tone 108 (586-(n+1)) ∧
      (z >>> (n+1))%2^171≠mark) && check u n (tick z)

set_option maxRecDepth 2048
set_option exponentiation.threshold 1024
theorem verified : ∀ u : Fin 14, check u.val 102 (start u.val)=true := by decide +kernel

theorem target : ∀ u : Fin 14, ∀ i : Fin 267,
    endRow u.val (-170+↑i.val)=(goal u.val).testBit i.val := by decide +kernel

theorem recover {u : Fin 14} {x : Row} {n p : Nat} (h : Track x 108)
    (last : Started u.val (run x 586)) (l : n≤102) (ok : check u.val n p=true) :
    Strip (frame x (586-n)) (-756) 267 p ∧
    ∀ s, 586-n≤s → s<586 → ¬detector.fires (run x s) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.sub_zero]
    rw [check,decide_eq_true_eq] at ok
    refine ⟨?_,by intro _ _ _;omega⟩
    intro i hi
    rw [frame,show (-756:Int)+↑i+↑(586:Nat)= -170+↑i by omega,
      last _ (by omega),target u ⟨i,hi⟩,←ok,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and]
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b,c⟩,e⟩ := ok
    obtain ⟨f,g⟩ := ih (by omega) e
    rw [show 586-n=586-(n+1)+1 by omega] at f
    have w : Strip (frame x (586-(n+1))) (-756+↑(267:Nat)) 9
        ((extend (n+1) p >>> 267)%512) := by
      rw [b]
      exact h _ (by change _≤586;omega)
    have r := Restart.backwards w f
    refine ⟨?_,?_⟩
    · intro i hi
      have z := congrArg (fun v : Nat => v.testBit i) a
      dsimp only at z
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true hi,
        Bool.true_and,Bool.true_and] at z
      exact (r _ (by omega)).trans z
    · intro s lo hi
      by_cases t : 586-n≤s
      · exact g _ t hi
      rw [show s=586-(n+1) by omega,fires]
      intro bad
      have z := Decoy.window r (by omega) (by omega) bad
      rw [show (-170-↑(586-(n+1))- -756:Int).toNat=n+1 by omega] at z
      exact c z

theorem quiet (p : Nat) : Quiet (endRow p) 108 := by
  have e : endRow p=endRow (p%14) := by unfold endRow;rw [modulo p]
  rw [e]
  intro x h e bad
  obtain ⟨s,l,r,_,f⟩ := bad
  change s<586 at l
  change -5≤(-489:Int)+↑s at r
  exact (recover (u:=⟨p%14,by omega⟩) h e (by decide) (verified _)).2 s (by omega) l f

end Rule30.HiddenTile.Siren.Entry

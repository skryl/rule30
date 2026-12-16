import Rule30.CouplerBeatVeto
import Rule30.CouplerDual

/-! The first eight symbols of a rotation of the Wicket target
are a genuine repeating trace after shortening its run of ones. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def note (t : Nat) := Wicket.Dual.target (t%8+2)

set_option maxHeartbeats 1000000 in
private theorem notationTest : ∀k : Fin 8,∀u : Fin 64,
    (states true k.val).testBit u.val=true →
      Wicket.Dual.letter (u.val.testBit 1) (u.val.testBit 2)=note k.val := by decide +kernel

theorem pulse (h : Ready x a) (v : x (a+3)=true) (e : t<8) :
    Wicket.Dual.trace x a t=note t := by
  have q := notationTest ⟨t,e⟩ ⟨word (run x t) (a-1) 6,short ..⟩
    (reached h v (by omega : t≤8)).2
  dsimp only at q
  rw [word_bit _ _ (show 1<6 by decide),word_bit _ _ (show 2<6 by decide),
    show a-1+↑(1:Nat)=a by omega,show a-1+↑(2:Nat)=a+1 by omega] at q
  exact q

theorem chain (h : Ready x a) (g : Through x a k) (e : t<8*k) :
    Wicket.Dual.trace x a t=note t := by
  have s := ready h (k:=t/8) (fun j l => g j (by omega))
  have v : run x (8*(t/8)) (a+3)=true := by
    cases w : run x (8*(t/8)) (a+3) with
    | true => rfl
    | false => exact False.elim (g _ (by omega : t/8<k) w)
  have q := pulse s v (by omega : t%8<8)
  rw [Wicket.Dual.trace,←run_add,show 8*(t/8)+t%8=t by omega,note,Nat.mod_mod] at q
  exact q

theorem fullPulse (a : Int) : Wicket.Dual.trace (clock a 0) a=note := by
  funext t
  exact chain (pure a) (k:=t+1)
    (fun j _ l => Bool.false_ne_true ((show run (clock a 0) (8*j) (a+3)=false from l).symm.trans
      (highs a j))) (by omega)

end Rule30.Coupler.Beat

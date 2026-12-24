import Rule30.CouplerStripeAbacusField

/-! A short prefix of the moving register repeats every eight
ticks. Its period controls the first three arithmetic bits while
every higher tap lies beyond the collision zone. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def octet (w : Nat) : Fin 8 := ⟨w%8,by omega⟩

private theorem check8 :
    Counter.orbit (192+8)%2^113=Counter.orbit 192%2^113 := by decide +kernel

theorem period : Clock.Returns Counter.one 112 192 8 := by
  intro j l
  by_cases p : j<0
  · rw [(Counter.root.after _).blank _ p,(Counter.root.after _).blank _ p]
  have g := congrArg (fun u : Nat => u.testBit j.toNat) check8
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,Bool.true_and] at g
  rw [show j=(↑j.toNat:Int) by omega,←Counter.read_eq,←Counter.read_eq]
  exact g

theorem far {i : Nat} (h : 3≤i) : 112<Counter.tap i := by
  have h3 : (112:Int)<Counter.tap 3 := (Counter.clock 3).outside period
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · omega
  have := Counter.increasing l
  omega

theorem repeats (n v : Nat) (j : Int) (h : j≤112) :
    phase n v j=ray Counter.one (192+(octet v).val) j := by
  have c := (period.later (t:=192+(octet v).val) (by omega)).times
    (Counter.start (width n)+v/8)
  have e : epoch n+v=192+(octet v).val+8*(Counter.start (width n)+v/8) := by
    unfold epoch octet
    dsimp
    omega
  rw [phase,e]
  exact c _ h

private theorem leader :
    ∀r : Fin 8,∀j : Fin 4,Counter.read (192+r.val) j.val=
      Duplex.front (true,digit r.val) j.val := by decide +kernel

theorem leading (n v : Nat) (j : Int) (h : j≤3) :
    phase n v j=Duplex.front (true,digit v) j := by
  rw [repeats _ _ _ (by omega)]
  by_cases p : j<0
  · rw [(Counter.root.after _).blank _ p]
    simp [Duplex.front]
    omega
  let u : Fin 4 := ⟨j.toNat,by omega⟩
  have g := leader (octet v) u
  rw [Counter.read_eq,show (↑u.val:Int)=j by dsimp [u];omega,
    show digit (octet v).val=digit v by
      exact congrArg (fun k : Nat => decide (k=1)) (show (octet v).val%2=v%2 by unfold octet;dsimp;omega)] at g
  exact g

end Rule30.WriteChain.Abacus

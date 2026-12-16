import Rule30.CopperGuardReel

/-! One fixed western half for each parity. Neither physical
input participates in construction of this stock. A high bit at
A+7 masks the near input in the nine-tick case. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

def pattern (A : Int) (e : Bool) : Row :=
  fun j => (guide e).testBit (j-(A-↑(delay e))).toNat
def plate (A : Int) (e : Bool) : Row := install (pattern A e) (delay e) A
def Shield (x : Row) (A : Int) (e : Bool) := ∀i<A+8,x i=plate A e i

variable {x : Row} {A : Int} {e a b : Bool}

theorem stock (A : Int) (e : Bool) (i : Int) (l : A-↑(delay e)≤i) :
    plate A e i=(guide e).testBit (i-(A-↑(delay e))).toNat := by
  rw [plate,install,if_neg (by omega)]
  rfl

theorem screen (f : Shield x A e) (i : Int) (l : i<A) :
    run x (delay e) i=run (plate A e) (delay e) i := by
  cases e
  · apply light_cone
    change ∀j : Int,i-↑(8:Nat)≤j → j≤i+↑(8:Nat) → x j=plate A false j
    exact fun j _ u => f j (by omega)
  change run x (1+8) i=run (plate A true) (1+8) i
  rw [run_add,run_add]
  apply light_cone
  intro j _ u
  change step x j=step (plate A true) j
  rw [step,step,f _ (by omega),f _ (by omega)]
  by_cases t : j+1<A+8
  · rw [f _ t]
  have s : j=A+7 := by omega
  rw [s,stock _ _ (A+7) (by change A-↑(9:Nat)≤A+7;omega),
    show (A+7-(A-↑(delay true))).toNat=16 by change (A+7-(A-↑(9:Nat))).toNat=16;omega,
    show (guide true).testBit 16=true by decide]
  simp [localRule]

theorem restored (f : Shield x A e) : Head (run x (delay e)) A := by
  have h : Head (run (plate A e) (delay e)) A := connected ..
  refine ⟨fun i v => (screen f i (by omega)).trans (h.1 i v),?_⟩
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<7
  · rw [word_bit _ _ z,word_bit _ _ z,screen f _ (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]

theorem prepare (f : Shield x A e)
    (g : Dart.Band x (A+8) (A+↑(delay e)+1) a b) : Ready x A e a b := by
  have y : ∀e a b : Bool,∀i : Fin (width e),
      (raw e a b).testBit i.val=
        if i.val<delay e+8 then (guide e).testBit i.val else
        if i.val=delay e+8 then !b else if i.val=2*delay e+1 then a else false :=
    by decide +kernel
  have v : 8≤delay e := by unfold delay;omega
  refine ⟨?_,restored f⟩
  intro i l
  rw [y e a b ⟨i,l⟩]
  dsimp only
  unfold width at l
  split
  · rw [f _ (by omega),stock _ _ _ (by omega),
      show (A-↑(delay e)+↑i-(A-↑(delay e))).toNat=i by omega]
  split
  · rw [show A-↑(delay e)+↑i=A+8 by omega,g.2.1]
  split
  · rw [show A-↑(delay e)+↑i=A+↑(delay e)+1 by omega,g.1]
  exact (g.2.2 _ (by omega) (by omega)).symm

end Rule30.Copper.GuardReel

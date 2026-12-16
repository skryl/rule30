import Rule30.CopperGuardReelCoast

/-! An alternative common plate. On a double miss this plate
forces a third, unconditional cancel packet. The western stock
does not depend on either bit or any higher cell. -/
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

namespace Stop

def guide := 33458732
def pattern (A : Int) : Row := fun j => guide.testBit (j-(A-13)).toNat
def plate (A : Int) : Row := install (pattern A) 13 A
def Shield (x : Row) (A : Int) := ∀i<A+12,x i=plate A i
def Gate (x : Row) (A : Int) (a b : Bool) := Shield x A ∧ Fresh x (A+14) a b

variable {x : Row} {A : Int} {a b : Bool}

theorem stock (A i : Int) (l : A-13≤i) :
    plate A i=guide.testBit (i-(A-13)).toNat := by
  rw [plate,install,if_neg (by omega)]
  rfl

theorem screen (f : Shield x A) (i : Int) (l : i<A) :
    run x 13 i=run (plate A) 13 i := by
  change run x (1+12) i=run (plate A) (1+12) i
  rw [run_add,run_add]
  apply light_cone
  intro j _ u
  change step x j=step (plate A) j
  rw [step,step,f _ (by omega),f _ (by omega)]
  by_cases t : j+1<A+12
  · rw [f _ t]
  have s : j=A+11 := by omega
  rw [s,stock _ (A+11) (by omega),show (A+11-(A-13)).toNat=24 by omega,
    show guide.testBit 24=true by decide]
  simp [localRule]

theorem Gate.head (g : Gate x A a b) : Head (run x 13) A := by
  have h : Head (run (plate A) 13) A := connected ..
  refine ⟨fun i v => (screen g.1 i (by omega)).trans (h.1 i v),?_⟩
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<7
  · rw [word_bit _ _ z,word_bit _ _ z,screen g.1 _ (by omega)]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]

def card (r s : Bool) := guide + (r.toNat <<< 25) + (s.toNat <<< 26)

theorem Gate.read (g : Gate x A a b) : run x 13 A=(!b) := by
  let r := x (A+12)
  let s := x (A+13)
  have z : ∀r s : Bool,∀i : Fin 27,(card r s).testBit i.val=
    if i.val<25 then guide.testBit i.val else if i.val=25 then r else s :=
    by decide +kernel
  have q : Has x (A-13) 27 (card r s) := by
    intro i l
    rw [z r s ⟨i,l⟩]
    dsimp only
    split
    · rw [g.1 _ (by omega),stock _ _ (by omega),
        show (A-13+↑i-(A-13)).toNat=i by omega]
    split
    · rw [show A-13+↑i=A+12 by omega]
    rw [show A-13+↑i=A+13 by omega]
  have c : ∀r s : Bool,(evolve (card r s) 13).testBit 0=(r||s) := by decide +kernel
  have f := q.after (m:=1) 13 (by decide) 0 (by decide)
  rw [c,show A-13+↑(13:Nat)+↑(0:Nat)=A by omega] at f
  have y := g.2.1
  rw [show A+14-2=A+12 by omega,show A+14-1=A+13 by omega] at y
  exact f.symm.trans y

end Stop

end Rule30.Copper.GuardReel

import Rule30.PentaBridgeSource
import Rule30.PentaVeilPrior

/-! The two masks differ but give the same total cost for generating
their respective singleton. This makes the final appointment common. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (line)
open Veil.Past (slotTime)
set_option Elab.async false

def calendar (b : Bool) : Nat → Nat
  | 0 => 18
  | 1 => if b then 19 else 275
  | _ => 283

private theorem number (b : Bool) (M : Veil.Key) (e : M 2=(!b))
    (i : Fin 3) : Veil.face 2 i.val M (tape b i.val)=calendar b i.val := by
  rcases i with ⟨_|_|_|i,h⟩
  · rw [show tape b 0=input b from rfl]
    exact Veil.begin_at M (input b)
  · cases b
    · rw [show tape false 1=[false,false] from rfl]
      change 3+8*(2+8*((if false=M 2 then 6 else 4)+8*0))=275
      rw [e];rfl
    rfl
  · rw [(born b).1]
    change 3+8*(3+8*((if b=M 2 then 6 else 4)+8*0))=283
    rw [e];cases b <;> rfl
  omega

theorem date (b : Bool) (i : Fin 3) :
    slotTime program q (input b) (phase b) i.val=calendar b i.val := by
  have v := (Veil.certified program q (input b) (loaded b) i.val
    (Veil.earlier_live program _ _ (active b i))).2
  exact v.trans (number b (key b) (masks b 2) i)

theorem cursor (b : Bool) (i : Fin 3) : Veil.cursor (calendar b i.val)=i.val := by
  rw [←date]
  exact (Veil.layout program q (input b) (loaded b) i.val
    (Veil.earlier_live program _ _ (active b i))).1

def epoch (b : Bool) (k : Nat) := 8*(calendar b k+8^k)
def site (b : Bool) (k : Nat) : Int := ↑(epoch b k)-↑(dist k)

theorem sample (b : Bool) (i : Fin 3) :
    run (raw b) (epoch b i.val) (site b i.val)=(tape b i.val).head?.getD false := by
  have h := Veil.read_phase program q (input b) (loaded b) i.val (active b i)
  have a := date b i
  unfold slotTime at a
  rw [a,Veil.literal,Veil.readAt,cursor,stepSize,taps i] at h
  rw [site,Int.sub_eq_add_neg,Int.add_comm]
  exact h

theorem same (b : Bool) : run (raw b) 2776 2749=b := by
  have z : run (raw b) (epoch b 2) (site b 2)=(tape b 2).head?.getD false := sample b 2
  rw [(born b).1,show epoch b 2=2776 by rfl,
    show site b 2=2749 by cases b <;> decide +kernel] at z
  exact z

end Rule30.Penta.Bridge

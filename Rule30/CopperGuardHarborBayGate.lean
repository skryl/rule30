import Rule30.CopperGuardHarborBay

/-! A complete physical step. The twentieth site has no influence
on the result at sites through ten. A stopped state must produce
the final detector code 3 one block later. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

private theorem table : ∀r : Fin 512,∀b e : Bool,
    Quick.Decade.next (live b+1024*(r.val+512*e.toNat))%1024=
      encode (command r.val b) := by decide +kernel

private theorem terminate : ∀r : Fin 1024,
    Quick.Decade.next (0x273+1024*r.val)%32=3 := by decide +kernel

theorem Ready.write (h : Ready x) :
    word (run x 10) 1 10=encode (command (operand x) (x 10)) := by
  let z := live (x 10)+1024*(operand x+512*(x 20).toNat)
  have m : word x 1 20=z := by
    rw [show 20=10+10 by decide,join,h.literal]
    change live (x 10)+1024*word x 11 10=z
    rw [show 10=9+1 by decide,join]
    change live (x 10)+1024*(word x 11 9+512*word x 20 1)=z
    rw [show word x 20 1=(x 20).toNat by simp [word]]
    rfl
  rw [forward h.1 m (by unfold z live;omega)]
  exact table ⟨operand x,short x 11 9⟩ (x 10) (x 20)

theorem Ready.go (h : Ready x) (p : command (operand x) (x 10)=some b) :
    Ready (run x 10) ∧ run x 10 10=b := by
  have e := h.write
  rw [p,encode,register] at e
  exact ⟨⟨h.boot.next.1,e.1⟩,e.2⟩

theorem Ready.stop (h : Ready x) (p : command (operand x) (x 10)=none) :
    Stopped (run x 10) := by
  refine ⟨h.boot.next.1,?_⟩
  rw [h.write,p]
  rfl

theorem Stopped.next (h : Stopped x) : plate (run x 10) 0=3 := by
  let z := 0x273 + 1024*word x 11 10
  have m : word x 1 20=z := by
    rw [show 20=10+10 by decide,join,h.2]
    rfl
  have e := forward h.1 m (by unfold z;omega)
  have l : Quick.Decade.next z%32=3 := terminate ⟨word x 11 10,short x 11 10⟩
  rw [show 10=5+5 by decide,join (run x (5+5))] at e
  change word (run x (5+5)) 1 5=3
  have b := short (run x (5+5)) 1 5
  omega

theorem Stopped.first (h : Stopped x) : FirstPair x 1 16 := by
  have v : gate x 1=3 := h.next
  have m : Misses x 1 := by
    intro i l
    rw [show i=0 by omega]
    exact front (u:=none) h.2
  have e := h.boot.shift (k:=1) ⟨m,by omega⟩
  rw [v] at e
  exact e

end Bay

end Rule30.Copper.GuardHarbor

import Rule30.LampStopBorrowBellEighteenLoop

/-!
Seven adjacent sites mark phase zero. The site at −8, read with
that mark, reports the stored bit. The detector has no clock input.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def Stamp (x : Row) := Has x (-24) 7 0x37
def High (x : Row) := Stamp x ∧ x (-8)=true


def matchAt (w t i : Nat) :=
  (List.range 7).all fun d =>
    (Packet.evolve w t).testBit (i-t+d)==(0x37:Nat).testBit d

private theorem test : ∀b : Bool, ∀r : Fin 18,
    matchAt (patch b) r.val 29 = decide (r.val=0) := by decide +kernel

variable {x : Row} {b : Bool} {w i t k : Nat} {a : Int}

theorem check (h : Has x a k w) (p : a+↑i= -24) (l : t≤i) (g : t+i+7≤k) :
    Stamp (run x t) ↔ matchAt w t i=true := by
  rw [matchAt,List.all_eq_true]
  have e (d : Nat) (u : d<7) :
      (Packet.evolve w t).testBit (i-t+d)=run x t (-24+↑d) := by
    have c := h.after (m:=i-t+7) t (by omega) (i-t+d) (by omega)
    rwa [show a+↑t+↑(i-t+d:Nat)= -24+↑d by omega] at c
  constructor
  · intro f d m
    have u := List.mem_range.mp m
    rw [beq_iff_eq,e d u,f d u]
  intro f d u
  exact (beq_iff_eq.mp (f d (List.mem_range.mpr u))).symm.trans (e d u)

theorem stamp (h : Fits x (board b)) (t : Nat) :
    Stamp (run x t) ↔ t%18=0 := by
  have l : t%18<18 := by omega
  have q := check (i:=29) (t:=t%18) (region (rolling h (t/18)))
    (by decide) (by omega) (by omega)
  rw [←run_add,show 18*(t/18)+t%18=t by omega,test b ⟨t%18,l⟩] at q
  simpa using q

theorem sense (h : Fits x (board b)) (n : Nat) :
    run x (18*n) (-8)=b := by
  rw [rolling h n _ (by decide)]
  cases b <;> decide +kernel

theorem high (h : Fits x (board b)) (t : Nat) :
    High (run x t) ↔ t%18=0 ∧ b=true := by
  rw [High,stamp h]
  by_cases l : t%18=0
  · have e := sense h (t/18)
    rw [show 18*(t/18)=t by omega] at e
    rw [e]
  simp [l]

end Rule30.LampStop.Borrow.Bell.Eighteen

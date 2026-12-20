import Rule30.LampStopBorrowBellEighteenRead

/-!
At site −9 a single bit commits the register. The other cells
through site zero are common and the east stays arbitrary.
The detector is silent before commitment.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def header (b : Bool) := slot (pin b) 17 (board b)
def start (b : Bool) := if b then 0x155d5d00bcc else 0x15555d00bcc

private theorem first : ∀b : Bool,∀i : Fin 41,
    (start b).testBit i.val=header b (-40+↑i.val) := by decide +kernel

private theorem clear : ∀b : Bool,∀t : Fin 17,
    matchAt (start b) t.val 16=false := by decide +kernel

theorem written (b : Bool) : header b (-9)=b := by cases b <;> decide +kernel

theorem one (b : Bool) (i : Int) (l : i≠ -9) : header b i=header false i := by
  rw [header,header,slot,slot]
  split
  · rename_i z
    symm
    exact Quint.Wire.link (j:=1) (pin_link b) (sites false) (sites b)
      (fun i r=>by rw [board,board,if_pos (by omega),if_pos (by omega)]) i z
  rw [show (pin b).bits=0x15555 ||| (b.toNat <<< 7) by cases b <;> decide,
    Nat.testBit_or,Nat.testBit_shiftLeft,
    show (pin false).bits=0x15555 by decide]
  have h : ∀n : Nat,n≠7 → (decide (7≤n) && b.toNat.testBit (n-7))=false := by
    intro n d
    by_cases e : n<7
    · rw [decide_eq_false (by omega),Bool.false_and]
    rw [show n-7=n-8+1 by omega,Nat.testBit_add_one]
    cases b <;> simp
  rw [h _ (by omega),Bool.or_false]

variable {x : Row} {b : Bool}

theorem commit (h : Fits x (header b)) : Fits (run x 17) (board b) := advance (pin_valid b) h

theorem quiet (h : Fits x (header b)) (t : Nat) (l : t<17) : ¬Stamp (run x t) := by
  have a : Has x (-40) 41 (start b) := by
    intro i u
    rw [h _ (by omega)]
    exact first b ⟨i,u⟩
  rw [check (i:=16) a (by decide) (by omega) (by omega),clear b ⟨t,l⟩]
  decide

theorem detector (h : Fits x (header b)) (t : Nat) :
    High (run x t) ↔ (∃n : Nat,t=17+18*n) ∧ b=true := by
  by_cases l : t<17
  · constructor
    · exact fun g=>False.elim (quiet h t l g.1)
    rintro ⟨⟨n,e⟩,_⟩
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 17≤t by omega)
  rw [run_add,high (commit h)]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨⟨r/18,by omega⟩,e⟩
  rintro ⟨⟨n,e⟩,a⟩
  exact ⟨by omega,a⟩

end Rule30.LampStop.Borrow.Bell.Eighteen

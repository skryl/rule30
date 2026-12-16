import Rule30.PentaTollSwiftRingEntry

/-! Actual site 4 carries the input. The three output contacts
are the usual Swift samples at site −1. Each designated contact
equals a later input with exact lag. The other taps stay low. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def register (x : Row) (j : Nat) := run x (344+length*j) 4
def taps (x : Row) := voice (run x 344)
def contact (j : Nat) := 12*(j/4)+(if j%4=3 then 5 else j%4)
def Active (k : Nat) := k%12<3 ∨ k%12=5

theorem site (x : Row) (k : Nat) :
    taps x k=run x (344+(length*(k/3)+offset (k%3))) (-1) := by
  rw [taps,voice,←run_add]

theorem ordered (i j : Nat) (l : i<j) : contact i<contact j := by
  unfold contact
  split <;> split <;> omega

theorem causal (j : Nat) :
    length*(contact j/3)+offset (contact j%3)<length*(j+2) := by
  unfold length contact offset
  split <;> split <;> first | omega | split <;> omega

theorem active (k : Nat) : Active k ↔ ∃j,k=contact j := by
  constructor
  · rintro (a|b)
    · exact ⟨4*(k/12)+k%12,by rw [contact,if_neg (by omega)];omega⟩
    exact ⟨4*(k/12)+3,by rw [contact,if_pos (by omega)];omega⟩
  rintro ⟨i,rfl⟩
  unfold Active contact
  split <;> omega

variable {x : Row} {a b : Bool}

namespace Input
variable (h : Input x a b)
include h

theorem receives (j : Nat) :
    register x j=if j%4=1 then b else a := by
  have f := (h.reached.data (2*j)).1
  rw [register,run_add,show length*j=period*(2*j) by unfold length period;omega,f,assign]
  by_cases u : j%4=1
  · rw [if_pos (by omega : (2*j)%8=2 ∨ (2*j)%8=3),if_pos u]
  rw [if_neg (by omega : ¬((2*j)%8=2 ∨ (2*j)%8=3)),if_neg u]
  split
  · rfl
  rw [if_neg (by omega)]

theorem outputs (k : Nat) :
    Ring.taps x k=if k%12<3 then a else if k%12=5 then b else false := by
  have z : length*(k/3)=period*(2*(k/3)) := by unfold length period;omega
  rw [Ring.taps,voice,z,offset]
  by_cases l : k%3=2
  · rw [if_neg (by omega : ¬k%3=0),if_neg (by omega : ¬k%3=1),
      show period*(2*(k/3))+69545=period*(2*(k/3)+1)+8 by unfold period;omega,
      (h.reached.light _).2,lamp]
    have f : ((2*(k/3)+1)%8=0 ∨ (2*(k/3)+1)%8=1) ↔ k%12<3 := by omega
    have g : (2*(k/3)+1)%8=3 ↔ k%12=5 := by omega
    simp only [f,g]
  have t := h.reached.light (2*(k/3))
  have f : ((2*(k/3))%8=0 ∨ (2*(k/3))%8=1) ↔ k%12<3 := by omega
  have g : ¬(2*(k/3))%8=3 := by omega
  have m : ¬k%12=5 := by omega
  by_cases b0 : k%3=0
  · rw [if_pos b0,t.1,lamp]
    simp only [f,if_neg g,if_neg m]
  rw [if_neg b0,if_pos (by omega : k%3=1),t.2,lamp]
  simp only [f,if_neg g,if_neg m]

theorem returnBit (j : Nat) : register x (j+2)=Ring.taps x (contact j) := by
  rw [h.receives,h.outputs,contact]
  by_cases b : j%4=3
  · rw [if_pos b,if_pos (by omega : (j+2)%4=1),if_neg (by omega),if_pos (by omega)]
  rw [if_neg b,if_neg (by omega : ¬(j+2)%4=1),if_pos (by omega)]

theorem dark (k : Nat) (g : ¬Active k) : Ring.taps x k=false := by
  unfold Active at g
  rw [h.outputs,if_neg (by omega),if_neg (by omega)]

end Input
end Rule30.Penta.Toll.Swift.Ring

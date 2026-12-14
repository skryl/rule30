import Rule30.WatchHeadPilotSerial

/-!
An application to ranks with seven-bit symbols 78 and 104. Both
codes are divisible by thirteen. A cyclic instruction index modulo
twelve is consequently present in the actual marker, independent
of every symbol in the current payload. One fixed raw bit reports
any chosen entry at a fixed offset less than one strobe.
-/
namespace Rule30.HeadPilot

namespace Twelve
open Ruler (frame)

def scale (j : Nat) := 2^(7*j)
def phase (i : Nat) := scale i%13
def launch (j h : Nat) := scale j*(13*h+1)
def code (b : Bool) := if b then 6 else 8
def head (b : Bool) (h : Nat) := code b+128*h
def cost (j : Nat) (b : Bool) := scale j*(127-13*code b)
def atEntry (x : Row) (i : Nat) := frame x (delay (phase i)) 2

theorem period (j : Nat) : phase (j+12)=phase j := by
  rw [phase,phase,scale,scale,Nat.mul_add,Nat.pow_add,Nat.mul_mod,
    show 2^(7*12)%13=1 by decide +kernel,Nat.mul_one,Nat.mod_mod]

theorem wrap (j : Nat) : phase j=phase (j%12) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases p : j<12
    · rw [Nat.mod_eq_of_lt p]
    have g := period (j-12)
    rw [show j-12+12=j by omega] at g
    rw [g,ih _ (by omega),show (j-12)%12=j%12 by omega]

theorem index (j h : Nat) : (launch j h)%13=phase (j%12) := by
  rw [←wrap,launch,phase,Nat.mul_mod,show (13*h+1)%13=1 by omega,
    Nat.mul_one,Nat.mod_mod]

theorem counter (j h : Nat) : marker (live (launch j h))=phase (j%12) := by
  rw [read,index]

theorem entry (j h i : Nat) (a : i<12) :
    atEntry (live (launch j h)) i=decide (j%12=i) := by
  have u : ∀ r s : Fin 12,phase r.val=phase s.val ↔ r.val=s.val := by decide +kernel
  rw [atEntry,serial _ _ (by unfold phase;omega),index,Bool.eq_iff_iff,
    decide_eq_true_iff,decide_eq_true_iff]
  exact u ⟨j%12,by omega⟩ ⟨i,a⟩

theorem increasing (j : Nat) : scale (j+1)=scale j*128 := by
  rw [scale,scale,Nat.mul_succ,Nat.pow_add]

theorem pop (j h : Nat) (b : Bool) :
    launch j (head b h)+cost j b=launch (j+1) h := by
  rw [launch,cost,launch,increasing,←Nat.mul_add,Nat.mul_assoc]
  congr 1
  cases b <;> simp [head,code] <;> omega

/-- Deletion, followed by any extension whose encoded value is
divisible by thirteen, physically advances the marker once. -/
theorem transfer (j h extra : Nat) (b : Bool) :
    let t := cost j b+scale (j+1)*(13*extra)
    let x := live (launch j (head b h))
    0<t ∧ frame x (32*t)=live (launch (j+1) (h+extra)) ∧
      marker (frame x (32*t))=phase ((j+1)%12) := by
  have z : 0<cost j b :=
    Nat.mul_pos (Nat.two_pow_pos _) (by cases b <;> decide)
  have g : launch j (head b h)+(cost j b+scale (j+1)*(13*extra))=
      launch (j+1) (h+extra) := by
    rw [←Nat.add_assoc,pop,launch,launch,←Nat.mul_add]
    congr 1
    omega
  dsimp only
  rw [advance,g,counter]
  exact ⟨by omega,rfl,rfl⟩

end Twelve
end Rule30.HeadPilot

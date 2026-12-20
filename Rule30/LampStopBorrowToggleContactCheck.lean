import Rule30.LampStopBorrowToggleRun
import Rule30.LampStopQuintWireLink
import Rule30.LampStopQuintReceiver

/-!
One contact enters the stationary register. The first two stages
have widths 16, last 13 and 12 ticks, and end at sites 7 and 4.
Their independent 24-site successor ends at site 0. Its pressure
is that of the first record of a HOLD.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open HiddenTile
open Ruler (frame)
open Restart (under)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def header (b : Bool) : Word :=
  if b then ⟨0x8901,0x3bb0eff⟩ else ⟨0x0901,0x3bb8eff⟩
def lane (b : Bool) : Word :=
  if b then ⟨0x5303,0xb8efbb⟩ else ⟨0xc583,0x3e033b⟩
def idle (b : Bool) : Word :=
  if b then ⟨0xe35ea0,0xeeeeecc0cee0⟩ else ⟨0xf1aaa0,0xcee0cee0cee0⟩

theorem equal (b : Bool) : (idle b).code=(pulse false b 0).code := by cases b <;> rfl

theorem idle_valid (b : Bool) : (idle b).Valid := by
  cases b
  · exact Verify.valid (m:=5) (by decide +kernel)
  exact Verify.valid (m:=6) (by decide +kernel)

def checks (w : Word) (t : Nat) :=
  w.bits<2^16 ∧ Verify.test w 18 0 ((List.range 4).map fun i => 2^16*i+w.bits) t=true

theorem header_valid (b : Bool) : checks (header b) 13 := by
  unfold checks
  cases b <;> decide +kernel

theorem lane_valid (b : Bool) : checks (lane b) 12 := by
  unfold checks
  cases b <;> decide +kernel

theorem start_link (b : Bool) :
    Quint.Wire.agrees (header false) (header b) 13 16 (lane false).bits (lane b).bits=true := by
  cases b <;> decide +kernel

theorem end_link (b : Bool) :
    Quint.Wire.agrees (lane false) (lane b) 12 24 (idle false).bits (idle b).bits=true := by
  cases b <;> decide +kernel

theorem common : ∀b, ∀i : Fin 15,
    (header b).bits.testBit i.val=(header false).bits.testBit i.val := by decide +kernel

theorem header_pin (b : Bool) : (header b).bits.testBit 15=b := by cases b <;> decide

def block (w : Word) (t : Nat) (j : Int) (y : Row) : Row := fun i =>
  if i<j-↑t then under w.clock j t y i
  else w.bits.testBit (i-(j-↑t)).toNat

variable {x y : Row} {j : Int} {t : Nat} {w : Word}

theorem block_sites (w : Word) (t : Nat) (j : Int) (y : Row) :
    Strip (block w t j y) (j-↑t) 16 w.bits := by
  intro i _
  rw [block,if_neg (by omega),show (j-↑t+↑i-(j-↑t)).toNat=i by omega]

theorem advance (v : checks w t) (l : t<17)
    (h : ∀i,i<j-↑t+16 → x i=block w t j y i) :
    ∀i,i<j → run x t i=y i := by
  have z : Strip x (j-↑t) 16 w.bits := by
    intro i a
    rw [h _ (by omega)]
    exact block_sites _ _ _ _ i a
  apply Quint.Receiver.restore (a:=w.clock)
  · intro i p
    rw [h _ (by omega),block,if_pos p]
  intro r u
  rw [show j-↑t=j-↑t+13-13 by omega]
  obtain ⟨p,m,g⟩ := Restart.packed x (j-↑t+16) 2
  have a := Pace.join (j:=j-↑t+16) (l:=16) (by
    rw [show j-↑t+16-↑(16:Nat)=j-↑t by omega]
    exact z) g v.1
  have c : Strip (frame x 0) (j-↑t+13-13) 18 (2^16*p+w.bits) := by
    rw [Ruler.origin,show j-↑t+13-13=j-↑t+16-↑(16:Nat) by omega]
    exact a
  exact Quint.Verify.sound c (List.mem_map.mpr ⟨p,List.mem_range.mpr m,rfl⟩)
    (by omega) v.2 r (by omega) (by omega)

end Rule30.LampStop.Borrow.Toggle.Contact

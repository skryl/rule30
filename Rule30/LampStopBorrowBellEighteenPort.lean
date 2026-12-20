import Rule30.LampStopBorrowBellEighteenUniform
import Rule30.LampStopBorrowToggleContactStart

/-!
The register also accepts a single live bit at site 7, with
absolutely no assumptions on sites to its east. A thirteen-tick
header and an eight-tick lane turn it into the recurrent word.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open HiddenTile (Strip)
open Ruler (frame)
open Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def lane (b : Bool) : Word :=
  if b then ⟨0x4c8,0xbbf8⟩ else ⟨0xd10,0xbbb0⟩

theorem lane_valid (b : Bool) : checks (lane b) 12 1 8 := by
  unfold checks
  cases b <;> decide +kernel

theorem start_link (b : Bool) :
    Quint.Wire.agrees (Toggle.Contact.header false) (Toggle.Contact.header b) 13 12
      (lane false).bits (lane b).bits=true := by
  cases b <;> decide +kernel

theorem end_link (b : Bool) :
    Quint.Wire.agrees (lane false) (lane b) 8 18 (word false).bits (word b).bits=true := by
  cases b <;> decide +kernel

def lower (b : Bool) := slot (lane b) 8 (board b)
def entry (b : Bool) := Toggle.Contact.block (Toggle.Contact.header b) 13 5 (lower b)
def launchPad := entry false

variable {x : Row} {b : Bool}

theorem lower_sites (b : Bool) : Strip (lower b) (-7) 12 (lane b).bits := by
  intro i _
  rw [lower,slot,if_neg (by omega),show (-7+↑i-(1-↑(8:Nat)):Int).toNat=i by omega]

theorem lower_common (b : Bool) : ∀i,i< -7 → lower false i=lower b i := by
  intro i l
  rw [lower,lower,slot,slot,if_pos (by omega),if_pos (by omega)]
  exact Quint.Wire.link (j:=1) (end_link b) (sites false) (sites b)
    (fun i r=>by rw [board,board,if_pos (by omega),if_pos (by omega)]) i l

theorem independent (b : Bool) : ∀i,i<7 → launchPad i=entry b i := by
  intro i l
  rw [launchPad,entry,entry,Toggle.Contact.block,Toggle.Contact.block]
  split
  · rename_i g
    exact Quint.Wire.link (j:=5) (start_link b) (lower_sites false) (lower_sites b)
      (lower_common b) i g
  exact (Toggle.Contact.common b ⟨(i+8).toNat,by omega⟩).symm

theorem feed (h : ∀i,i<7 → x i=launchPad i) (e : x 7=b) :
    ∀i,i<8 → x i=entry b i := by
  intro i l
  by_cases q : i<7
  · exact (h i q).trans (independent b i q)
  rw [show i=7 by omega,e]
  exact (Toggle.Contact.header_pin b).symm

theorem lower_step (h : ∀i,i<5 → x i=lower b i) : Fits (run x 8) (board b) := by
  have v := lane_valid b
  have z : Strip x (-7) 12 (lane b).bits := by
    intro i a
    rw [h _ (by omega)]
    exact lower_sites b i a
  have d : ∀i,i<1 → run x 8 i=board b i := by
    apply Quint.Receiver.restore (a:=(lane b).clock)
    · intro i l
      rw [h _ (by omega),lower,slot,if_pos l]
    intro r u
    rw [show (1:Int)-↑(8:Nat)=6-13 by decide]
    obtain ⟨p,n,g⟩ := HiddenTile.Restart.packed x 5 1
    have a := HiddenTile.Pace.join (j:=5) (l:=12) z g v.1
    have c : Strip (frame x 0) (6-13) (12+1) (2^12*p+(lane b).bits) := by
      rw [Ruler.origin]
      exact a
    exact Quint.Verify.sound c (List.mem_map.mpr ⟨p,List.mem_range.mpr n,rfl⟩)
      v.2.1 v.2.2 r (by omega) (by omega)
  exact fun i l=>d i (by omega)

theorem enter (h : ∀i,i<7 → x i=launchPad i) (e : x 7=b) :
    Fits (run x 21) (board b) := by
  rw [show 21=13+8 by decide,run_add]
  exact lower_step (Toggle.Contact.advance (j:=5) (y:=lower b) (Toggle.Contact.header_valid b)
    (by decide) (feed h e))

def cap (b : Bool) := if b then 0x890188589699e else 0x90188589699e

private theorem prepared : ∀b : Bool,∀i : Fin 52,
    (cap b).testBit i.val=entry b (-44+↑i.val) := by decide +kernel

private theorem before : ∀b : Bool,∀r : Fin 21,
    matchAt (cap b) r.val 20=false := by decide +kernel

theorem quietEntry (h : ∀i,i<7 → x i=launchPad i) (e : x 7=b)
    (t : Nat) (l : t<21) : ¬Stamp (run x t) := by
  have a : Packet.Has x (-44) 52 (cap b) := by
    intro i u
    rw [feed h e _ (by omega)]
    exact prepared b ⟨i,u⟩
  rw [check (i:=20) a (by decide) (by omega) (by omega),before b ⟨t,l⟩]
  decide

theorem signal (h : ∀i,i<7 → x i=launchPad i) (e : x 7=b) (t : Nat) :
    High (run x t) ↔ (∃n : Nat,t=21+18*n) ∧ b=true := by
  by_cases l : t<21
  · constructor
    · exact fun g=>False.elim (quietEntry h e t l g.1)
    rintro ⟨⟨n,a⟩,_⟩
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 21≤t by omega)
  rw [run_add,high (enter h e)]
  constructor
  · rintro ⟨a,z⟩
    exact ⟨⟨r/18,by omega⟩,z⟩
  rintro ⟨⟨n,a⟩,z⟩
  exact ⟨by omega,z⟩

theorem area (i : Nat) (l : i<31) :
    launchPad (6-↑i)=(0x9018858:Nat).testBit (30-i) := by
  have z : ∀j : Fin 31,(cap false).testBit (50-j.val)=(0x9018858:Nat).testBit (30-j.val) :=
    by decide +kernel
  rw [launchPad,show (6:Int)-↑i= -44+↑(50-i:Nat) by omega,←prepared false ⟨50-i,by omega⟩]
  exact z ⟨i,l⟩

end Rule30.LampStop.Borrow.Bell.Eighteen

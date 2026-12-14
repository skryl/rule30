import Rule30.PortWriteGateRead

/-!
An ordinary one-bit difference at site 257 is first read out by
the 95th command. At the previous visit, the two gate interfaces
differ in the final operand alone. A separate diagnostic sets
that one operand after the launch and changes the result.
-/
namespace Rule30.PortWrite.Gate
open Plan.Packed (pack)

def small : Nat := 319
def large : Nat := 319+2^256

theorem distinct (i : Nat) :
    large.testBit i=(small.testBit i ^^ decide (i=256)) := by
  have e : large=small ^^^ 2^256 := by decide
  rw [e,Nat.testBit_xor,Nat.testBit_two_pow]
  simp [eq_comm]

theorem ordinary (i : Int) :
    row large.testBit i=(row small.testBit i ^^ decide (i=257)) := by
  rw [row,row,start,start,load,load]
  split
  · simp [show i≠257 by omega]
  rw [distinct]
  simp only [show (i-1).toNat=256 ↔ i=257 by omega]

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

private theorem common_answers (k : Fin 95) :
    (iterateSource update small k.val).testBit 0=
      (iterateSource update large k.val).testBit 0 := by
  decide +revert +kernel

theorem early (k : Nat) (h : k<95) :
    record small.testBit k 0=record large.testBit k 0 := by
  rw [repeated,repeated]
  exact common_answers ⟨k,h⟩


theorem windows :
    pack (record small.testBit 94) 9=319 ∧
    pack (record large.testBit 94) 9=63 := by
  rw [repeated,repeated]
  have e (x : Nat) : pack x.testBit 9=x%512 := (show Packed.Fits x.testBit x 9 from
    fun _ _ => rfl).low
  rw [e,e]
  decide +kernel

theorem active : Ready small.testBit ∧ Ready large.testBit := by
  rw [Ready,Ready]
  decide +kernel

theorem answer :
    record small.testBit 95 0=false ∧ record large.testBit 95 0=true := by
  rw [repeated,repeated]
  decide +kernel

theorem change_one :
    run (row small.testBit) 1330 (-189)=false ∧
    run (row large.testBit) 1330 (-189)=true ∧
    run (single (station small.testBit 94) 9) 14 (-1)=true := by
  have a := at_site small.testBit 95 0
  have b := at_site large.testBit 95 0
  refine ⟨a.trans answer.1,b.trans answer.2,?_⟩
  exact (active.1.sensitive 94 answer.1 ⟨2,by decide⟩).1

end Rule30.PortWrite.Gate

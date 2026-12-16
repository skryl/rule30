import Rule30.PentaSlantSignal

/-! One high of an active 100 packet normally returns unchanged.
Erasing just that cell at the return launches a fresh front from
the slot's bottom ray after exactly 161 ticks. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Pace
set_option Elab.async false

def crack := 0x118cb884632ead3decab4f7b294351c6d0d471b9e2bc5418af150e2bc5438af150e2bc54babcf7b82d3decab4d4b2ad3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem chip : (plate true 9 ^^^ 2^197)%2^384=crack := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem faces : ∀ i : Fin 161,(roll crack i.val)%4=clock false (9+i.val)%4 := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem landing : 35<seam.count ∧ seam.width 35≤384-2*161 ∧
    (roll crack 161)%2^(seam.width 35)=seam.value 35 := by decide +kernel

def scar (k : Nat) (u v : Word) :=
  change (slot k u true v) (release u) (site k u v (release u)+197)

theorem scarred (k : Nat) (u v : Word) :
    Strip (scar k u v) (site k u v (release u)) 384 crack := by
  have h := sample k u true v (release u) (by unfold release;omega)
  have p : release u%17=9 := (laterPhase false 0 u).2
  refine Strip.trim (k:=8226) (p:=plate true 9 ^^^ 2^197) ?_ (by decide) chip
  intro i e
  rw [scar,change,h _ e,plate,plate,show (release u+3)%17=(9+3)%17 by omega,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases g : i=197
  · subst i;simp
  simp [g,show 197≠i by omega];omega

theorem reenter {z : Row} {j : Int} {bs : List Piece}
    (h : Strip z j 384 crack) (d : Cold z j 9 bs) :
    Hot (Ruler.frame z 161) j bs := by
  have stages (i : Nat) (l : i≤161) : Cold (Ruler.frame z i) j (9+i) bs ∧
      Strip (Ruler.frame z i) j (384-2*i) (roll crack i) := by
    induction i with
    | zero => rw [Ruler.origin];exact ⟨d,h⟩
    | succ i ih =>
      obtain ⟨c,r⟩ := ih (by omega)
      rw [show 9+(i+1)=9+i+1 by omega,show 384-2*(i+1)=384-2*i-2 by omega]
      exact ⟨c.next (r.trim (by omega) (faces ⟨i,l⟩)),r.next⟩
  obtain ⟨a,b⟩ := stages 161 (by decide)
  exact ⟨a.phase_eq (by decide),35,landing.1,b.trim landing.2.1 landing.2.2⟩

end Rule30.Penta.Slant

import Rule30.DoubleRelayBobbinTrackLatchScript

/-! Reserving the two header addresses does not change the size of
the eighteen-state script table. It adds exactly one framed record
to each initial word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem unchanged (h : (enlarge a).B=a.B) : (enlarge a).size c=a.size c := by
  have j (s : Sym α) : (enlarge a).place s=a.place s := by cases s <;> rfl
  have f : (enlarge a).block c [true]=a.block c [true] := by
    funext s
    rw [Alphabet.block,h,j]
    rfl
  have d : (enlarge a).demand c=a.demand c := by
    funext p
    rw [Alphabet.demand,Alphabet.left,Alphabet.right,Alphabet.tape,f]
    rfl
  rw [Alphabet.size,Alphabet.capacity,h,d]
  rfl

namespace Script

theorem spare : (enlarge alphabet).B=alphabet.B := by
  rw [alphabet,Bobbin.Script.base,Alphabet.B,Alphabet.h]
  change 2^(Nat.log2 (3*(486+1)+2)+1+1)=4096
  have t : Nat.log2 (3*(486+1)+2)=10 := by
    have b : 10≤Nat.log2 (3*(486+1)+2) := (Nat.le_log2 (by decide)).mpr (by decide)
    have u : Nat.log2 (3*(486+1)+2)<11 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [t]

theorem header_length : (enlarge alphabet).size controller=12885098496 := by
  rw [unchanged _ _ spare]
  have t := Bobbin.Script.payloadExact
  rw [Bobbin.Script.payload,Alphabet.program_length] at t
  exact t

theorem total : ((List.ofFn program.rules).map List.length).sum=103080788024 := by
  rw [program,P,cost,header_length]

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem input_bound :
    (tape p s).length≤103081443328*(2*(2^s.x+2^s.y+2^s.pc.val+n*(2*n+5))+3) := by
  have t := literal_bound alphabet controller (cells p s)
  rw [header_length,spare,alphabet,Bobbin.Script.base,cells,Bobbin.Script.width,
    Nat.mul_comm _ (12885098496+20*4096),←Nat.mul_assoc] at t
  apply Nat.le_trans t
  have := Bobbin.Script.tape_length p
  omega

end Script
end Rule30.DoubleRelay.Bobbin.Track.Latch

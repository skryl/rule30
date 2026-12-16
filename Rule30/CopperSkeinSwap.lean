import Rule30.CopperSkeinEdit

/-! The edit commutes with the lower controller and the western receiver. One unprogrammed swap produces a valid input for every remaining command. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Toggle (join ray)

variable {x : Row} {n : Nat} {a : Bool} {w : Tape}

theorem moveOne (h : Packet x (front n (.swap::w)) (pin a)) :
    ∃ y, Packet y (front n w) (Op.swap.act (pin (!a))) ∧
      run (load n (.swap::w) (change x (front n (.swap::w)))) 78=load n w y := by
  rw [cons] at h ⊢
  obtain ⟨p,g⟩ := swap h
  rw [decompose]
  let j := atSite (front n w+3)
  have e : key .swap j (change x (front n w+3))=change x (front n w+3) := by
    funext i
    simp only [key,Op.size,Int.natCast_zero,Int.sub_zero]
    split
    · rename_i l
      rw [change,switchBit,if_neg (by omega),h.1 _ l]
      rfl
    rfl
  rw [e]
  exact ⟨_,p,ForwardLoom.Switch.install (calibrated n w) g⟩

theorem carry (h : Packet x (front n (.swap::w)) (pin a)) :
    Packet (run (load n (.swap::w) (change x (front n (.swap::w)))) (78*(w.length+1)))
      n ((Op.swap::w).foldl act (pin (!a))) := by
  obtain ⟨y,p,g⟩ := moveOne h
  rw [Nat.mul_succ,Nat.add_comm,run_add,g]
  exact finish p

theorem unfoldBit (n d : Nat) (w : Tape) (x : Row) :
    change (join (load n w x) d) (front n w)=
      join (load n w (change x (front n w))) d := by
  funext i
  by_cases a : i=atSite (front n w)+4
  · have b : ray d<i := by unfold ray;unfold atSite site at a;omega
    simp only [change,switchBit,join,load,fuse,if_pos a,
      if_neg (show ¬ i ≤ray d by omega),if_neg (show ¬i<atSite (front n w) by omega)]
  simp only [change,switchBit,join,load,fuse,if_neg a]

theorem rewrite (u : Tape) (h : Packet x (base (u++w)) (pin a)) :
    ∃ y,Packet y (front (coast (u++w).length) w) (u.foldl act (pin a)) ∧
      run (planted (u++w) x) (78*u.length)=
        join (load (coast (u++w).length) w y) (duration (u++w).length-78*u.length) := by
  obtain ⟨y,p,g⟩ := process (n:=coast (u++w).length) (w:=w) u h
  refine ⟨y,p,?_⟩
  rw [planted,ForwardLoom.Toggle.countdown (by unfold duration;rw [List.length_append];omega)
    (fun t v => before h t (by unfold duration;rw [List.length_append];omega)),g]

end Rule30.Copper.Skein

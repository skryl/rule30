import Rule30.CopperSkeinLogic

/-! The intervention changes the next raw register cells before the receiver can be reached, with the remainder of the program still present. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Toggle (join)
open Weft (Script)

theorem loaded {x : Row} {n : Nat} {b : State} {w : Tape} (u : Tape)
    (h : Packet x (front n (u++w)) b) :
    let y := run (load n (u++w) x) (78*u.length)
    let i := atSite (front n w)
    y (i+4)=decide (u.foldl act b=.first) ∧ y (i+6)=decide (u.foldl act b=.second) := by
  obtain ⟨z,g,p⟩ := process u h
  dsimp only
  rw [p,load,fuse,if_neg (by omega),fuse,if_neg (by omega)]
  exact ⟨g.tag.1,middle g⟩

theorem adjusted (u : Tape) {x : Row} {w : Tape} {n : Nat} {a : Bool}
    (h : Packet x (front n (Op.swap::u++w)) (pin a)) :
    let y := run (load n (Op.swap::u++w) (change x (front n (Op.swap::u++w)))) (78*(Op.swap::u).length)
    let i := atSite (front n w)
    let b := (Op.swap::u).foldl act (pin (!a))
    y (i+4)=decide (b=.first) ∧ y (i+6)=decide (b=.second) := by
  rw [List.cons_append] at h ⊢
  obtain ⟨z,g,p⟩ := moveOne h
  dsimp only
  rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,p]
  exact loaded u g

theorem displayed (u r w : Tape) (a : Bool) (h : u.foldl act .first=pin a) :
    let l := (u++(Op.swap::r++w)).length
    let b := (Op.swap::r).foldl act (pin (!a))
    let z := row (u++(Op.swap::r++w)) .first
    let y := switchBit (run z (78*u.length)) (tip l (Op.swap::r++w).length)
    let i := atSite (front (coast l) w)
    let result := run y (78*(Op.swap::r).length)
    result (i+4)=decide (b=.first) ∧ result (i+6)=decide (b=.second) := by
  obtain ⟨y,p,g⟩ := rewrite u (w:=Op.swap::r++w) (a:=true) (packet _ _)
  change Packet _ _ (u.foldl act .first) at p
  rw [h] at p
  rw [show pin true=.first from rfl] at g
  dsimp only
  have e (n d : Nat) (v : Tape) (y : Row) :
      switchBit (join (load (coast n) v y) d) (tip n v.length)=
        join (load (coast n) v (change y (front (coast n) v))) d :=
    unfoldBit _ _ _ _
  rw [row,g,e,ForwardLoom.Toggle.above _ _ _ _
    (by simp only [ForwardLoom.Toggle.ray,duration,atSite,site,front,List.length_append];omega),
    ForwardLoom.Toggle.above _ _ _ _
    (by simp only [ForwardLoom.Toggle.ray,duration,atSite,site,front,List.length_append];omega)]
  exact adjusted r p

end Rule30.Copper.Skein

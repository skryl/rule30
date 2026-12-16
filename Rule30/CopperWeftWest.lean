import Rule30.CopperWeftEast

/-! The inactive tape is the bare Flare plate. A past cone bounds the influence of an active prefix on that plate. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open Rotor.Front.Pair.Compass.Queue.Flare (Base)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Center.Reverse (word)

theorem raw (n : Nat) : Packet (plate (atSite n) 0) n .third := by
  constructor
  · exact fun _ _ => rfl
  have e : word (plate (atSite n) 0) (atSite n) 10=word (plate 0 0) 0 10 := by
    apply Center.words_equal
    intro i l
    unfold plate
    congr 1
    omega
  rw [e]
  decide +kernel

theorem remove (n : Nat) (u v : Tape) :
    Below (run (controller n (u++v)) (78*u.length)) (controller n v)
      (atSite (front n v)) := by
  obtain ⟨z,_,g⟩ := process (n:=n) (w:=v) u (raw (front n (u++v)))
  have e : load n (u++v) (plate (atSite (front n (u++v))) 0)=controller n (u++v) := by
    funext i
    rw [load,fuse]
    split
    · rfl
    exact (calibrated _ _ _ (by omega)).symm
  intro i l
  rw [←e,g,load,fuse,if_pos l]

theorem reserve (n : Nat) (u : Tape) (l : Nat) :
    Below (controller n (u++idle l)) (plate (atSite (front n (u++idle l))) 0)
      (atSite (front n (idle l))-32*↑(78*u.length:Nat)) := by
  have g : Base (run (controller n (u++idle l)) (78*u.length)) (atSite (front n (idle l))) 124 := by
    intro i h
    rw [remove n u (idle l) i h,idlePlate]
    rfl
  intro i h
  rw [past g i h,plate]
  exact same (by simp only [atSite,site,front,List.length_append];omega)

theorem quiet (n : Nat) (p : Nat) (v : Tape) :
    Above (controller n (idle p++v)) (plate (atSite (front n (idle p++v))) 0)
      (east n v p) := by
  have g := shared n (idle p) (v:=v) (w:=idle v.length) (by simp)
  rw [idleSize,←idlePlus,idlePlate] at g
  rw [show front n (idle p++v)=front n (idle (p+v.length)) by simp [front]]
  exact g

end Rule30.Copper.Weft

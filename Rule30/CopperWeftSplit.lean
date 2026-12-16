import Rule30.CopperWeftWest

/-! Arbitrary controller words can be joined without overlap by spacing the two active parts geometrically. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

/-- Split the initial controller at a fixed index determined by lengths alone.
The entire sector for either side can be prepared without the other input. -/
theorem splitTape (n : Nat) (u v : Tape) (d : Nat) (g : 22*u.length≤d) :
    controller n (u++idle d++v)=
      fuse (east n v (u.length+d))
        (controller n (idle (u.length+d)++v))
        (controller n (u++idle (d+v.length))) := by
  have h := shared n (u++idle d) (v:=v) (w:=idle v.length) (by simp)
  rw [List.append_assoc u (idle d) (idle v.length),←idlePlus,
    List.length_append,idleSize] at h
  apply combine (t:=78*u.length)
    (m:=atSite (front n (idle (d+v.length)))-32*↑(78*u.length:Nat)) h
  · intro i a b
    rw [reserve _ _ _ i b,quiet _ _ _ i a,
      show front n (u++idle (d+v.length))=front n (idle (u.length+d)++v) by
        simp only [front,List.length_append,idleSize];omega]
  · simp only [east,front,atSite,site,idleSize];omega
  intro i b
  have low : i<atSite (front n (idle d++v)) := by
    simp only [east,front,atSite,site,idleSize,List.length_append] at *
    omega
  rw [List.append_assoc,idlePlus u.length d,List.append_assoc,remove _ _ _ i low]
  have z := remove n (idle u.length) (idle d++v) i low
  rw [idleSize] at z
  exact z.symm

theorem skipHead (n : Nat) (u v : Tape) (d : Nat) (g : 22*u.length≤d) :
    Below (controller n (u++idle d++v)) (controller n (idle (u.length+d)++v))
      (east n v (u.length+d)) := by
  intro i b
  rw [splitTape _ _ _ _ g,fuse,if_pos b]

end Rule30.Copper.Weft

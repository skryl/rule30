import Rule30.TrackSpoolDuoStrikeLine
import Rule30.TrackSpoolDuoEast

/-! Read both terminal sites after the intervention, immediately
before the next regular prefix return. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q code Live)
open Quad.Cut (Changed Opposite hit before rows)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1800000

def tap (b : Bool) := if b then 12 else 40
theorem shortTap (b : Bool) : tap b<Quad.terminal.length := by cases b <;> decide +kernel
theorem bulb (b : Bool) (q : Q) :
    (cross (rows true (code q)) (before true (code q) Quad.terminal)).2[tap b]?=
      some (Quad.cursor q b) := by
  change (cross ((code q).drop 5) (cross ((code q).take 5) Quad.terminal).2).2[tap b]?=_
  rw [Quad.Cut.drop]
  cases b
  · exact (Quad.done q).1
  exact (Quad.done q).2

variable {q d : Q} {u w : Word} {i j e : Nat} {x : Row} {z : Int}

theorem read (b : Bool) (h : (cross Quad.east u).1=code q) (f : (cross (code q) w).1=code d)
    (k : Changed true q w i d) (l : i<w.length) :
    let v := u++(w++Quad.terminal)
    let y := hit (before true Quad.east v) (u.length+i)
    (cross (rows true Quad.east) y).2[u.length+(w.length+tap b)]?=
      some (Quad.cursor d b ^^ b) := by
  dsimp only
  obtain ⟨r,a,c⟩ := k
  have len := Quad.Cut.length true Quad.east u
  rw [Quad.Cut.append true h,←len,Quad.Cut.right,Cross.join,Quad.Cut.projection true h]
  dsimp only
  rw [List.getElem?_append_right (by rw [Cross.width];omega),Cross.width,
    Nat.add_sub_cancel_left,Quad.Cut.append true f,
    Quad.Cut.left _ _ (by rwa [Quad.Cut.length]),Cross.join,c,Quad.Cut.projected a]
  dsimp only
  have p : (hit (before true (code q) w) i).length=w.length := by
    rw [hit,List.length_modify,Quad.Cut.length]
  rw [List.getElem?_append_right (by rw [Cross.width,p];omega),Cross.width,p,
    Nat.add_sub_cancel_left,bulb]
  cases b
  · simp [Quad.cursor,a.1]
  simp [Quad.cursor,a.2]

def edited (x : Row) (z : Int) (e i : Nat) :=
  run (Quad.Cut.edit x (Quad.Cut.age true e) z i) (Quad.Cut.wait true e)

theorem timing (e : Nat) :
    Quad.Cut.age true e+Quad.Cut.wait true e=Quad.date (e+1) := by
  have := Nat.two_pow_pos e
  unfold Quad.Cut.age Quad.Cut.wait Quad.Cut.depth Quad.date Cross.time
  rw [if_pos rfl,if_pos rfl,Nat.pow_succ]
  omega

theorem probe (b : Bool) (o : Front.East x z)
    (y : Cross.view x 0 z (u++(w++Quad.terminal)).length=u++(w++Quad.terminal))
    (t : (u++(w++Quad.terminal)).length≤e)
    (h : (cross Quad.east u).1=code q) (f : (cross (code q) w).1=code d)
    (k : Changed true q w i d) (l : i<w.length) :
    edited x z e (u.length+i) (z-↑u.length-↑w.length-↑(tap b)+↑(Quad.date (e+1)))=
      (Quad.cursor d b ^^ b) := by
  have a : u.length+(w.length+tap b)<(u++(w++Quad.terminal)).length := by
    rw [List.length_append,List.length_append]
    have := shortTap b
    omega
  have s := Option.some.inj ((Quad.Cut.repeatAt o y t a true (u.length+i)).symm.trans
    (read b h f k l))
  rw [timing] at s
  rw [←s,edited]
  congr 1
  omega

end Rule30.TrackSpool.Duo.Strike

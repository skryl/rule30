import Rule30.TrackSpoolDuoPathResult
import Rule30.TrackSpoolDuoTwinPairCut
import Rule30.TrackSpoolDuoStrikeControl

/-! The last inverse layer after a physical edit. Any suffix after
a changed strip arrives with the opposite high bit and the same
low bit. The next token exposes both of them at the usual pins. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q code token)
open Quad.Cut (Changed before hit rows)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

variable {q d : Q} {u w : Word} {x : Row} {z : Int}
    {i j e : Nat}

theorem suffix (v : Word) (j : Nat)
    (h : (cross Quad.east u).1=code q) (f : (cross (code q) w).1=code d)
    (k : Changed true q w i d) (l : i<w.length) :
    let y := hit (before true Quad.east (u++(w++v))) (u.length+i)
    (cross (rows true Quad.east) y).2[u.length+(w.length+j)]?=
      (cross (code (Pair.changed d)) v).2[j]? := by
  dsimp only
  obtain ⟨r,a,c⟩ := k
  have r₀ : r=Pair.changed d := by
    rcases r with ⟨b,g⟩
    exact congr (congrArg Q.mk a.1) a.2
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
    Nat.add_sub_cancel_left,r₀]
  simp only [rows,before,Quad.Cut.firstRows,↓reduceIte,Quad.Cut.drop]

theorem probe {v : Word} (o : Front.East x z)
    (y : Cross.view x 0 z (u++(w++v)).length=u++(w++v))
    (t : (u++(w++v)).length≤e)
    (h : (cross Quad.east u).1=code q) (f : (cross (code q) w).1=code d)
    (k : Changed true q w i d) (l : i<w.length)
    (j : Nat) (m : j<v.length) :
    let Y := Strike.edited x z e (u.length+i)
    (cross (code (Pair.changed d)) v).2[j]?=
      some (Y (z-↑u.length-↑w.length-↑j+↑(Quad.date (e+1)))) := by
  have a : u.length+(w.length+j)<(u++(w++v)).length := by
    rw [List.length_append,List.length_append];omega
  have r := (suffix v j h f k l).symm.trans
    (Quad.Cut.repeatAt o y t a true (u.length+i))
  rw [Strike.timing] at r
  rw [r]
  dsimp only [Strike.edited]
  congr 2
  omega

def pins (y : Row) (z : Int) : Q :=
  ⟨Rule30.step y (z-6+1),y (z-12)⟩

theorem lights (q : Q) (b : Bool) :
    let f := fun j : Nat => (Quad.lamp q b)[j]?.getD false
    Q.mk (localRule (f 6) (f 5) (f 4)) (f 12)=q := by
  rcases q with ⟨a,c⟩
  cases b <;> cases a <;> cases c <;> decide +kernel

theorem contact {b : Bool} (o : Front.East x z)
    (y : Cross.view x 0 z (u++(w++token b)).length=u++(w++token b))
    (t : (u++(w++token b)).length≤e)
    (h : (cross Quad.east u).1=code q) (f : (cross (code q) w).1=code d)
    (k : Changed true q w i d) (l : i<w.length) :
    pins (Strike.edited x z e (u.length+i)) (z-↑u.length-↑w.length+↑(Quad.date (e+1)))=
      Pair.changed d := by
  let Y := Strike.edited x z e (u.length+i)
  let a := z-↑u.length-↑w.length
  let j := Quad.date (e+1)
  have read (r : Nat) (m : r<38) :
      (Quad.lamp (Pair.changed d) b)[r]?.getD false=Y (a-↑r+↑j) := by
    rw [Quad.lamp,probe o y t h f k l r (by rwa [Quad.tokenWidth])]
    rfl
  have p := lights (Pair.changed d) b
  dsimp only at p
  rw [read 6 (by decide),read 5 (by decide),read 4 (by decide),read 12 (by decide)] at p
  change pins Y (a+↑j)=_
  rw [pins,Rule30.step]
  rw [←p]
  congr 3 <;> omega

end Rule30.TrackSpool.Duo.Twins.Path.Hit

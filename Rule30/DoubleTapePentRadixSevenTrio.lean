import Rule30.DoubleTapePentRadixSevenPath

/-! Two uses of the same three-input serial interface. The outgoing
row immediately after the third write retains all accepted digits
and the complete unread western tape. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first second third replace shift)
open Toggle (routeIn Op)
open Three (Pin word output)
open Fir (view)
open Recurrent (frame)

def Released (x : Row) (z : Int) (y : Row) (i : Value) :=
  Held (view (run x 93) (z-50)) y (output i)

def Trio (x : Row) (z : Int) (y : Row) (i : Value) :=
  Pin x z (stage carryCode (stage carryCode y)) first i

def hop (x : Row) (z : Int) (b : Bool) := run (replace x z b) 1326
def pairRow (x : Row) (z : Int) (a b : Bool) := hop (hop x z a) (z-612) b
def transfer (x : Row) (z : Int) (a b c : Bool) :=
  replace (pairRow x z a b) (z-1224) c
def Display (x : Row) (z : Int) (i : Value) :=
  x z=first i ∧ run x 1326 (z-612)=second i ∧ run x 2652 (z-1224)=third i

variable {x y : Row} {z : Int} {i : Value}

theorem Released.send {k : Code} (g : Released x z (stage k y) i)
    (len : cost k=84) (o : Op) (r : Value)
    (h : apply k (output i)=entry (routeIn o r)) :
    Pin (run x 1326) (z-612) y o r := by
  have a := Held.step (a:=k) (y:=Toggle.gate y) g
  rw [len,h] at a
  have e : frame (view (run x 93) (z-50)) 84=view (run x 1185) (z-554) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at a
  have b := Pin.enter (y:=y) (o:=o) (i:=r) a
  rwa [←run_add,show z-554-58=z-612 by omega] at b

theorem advance (g : Pin x z (stage carryCode y) first i) (v : Bool) :
    Pin (hop x z v) (z-612) y first (shift i v) :=
  Released.send (k:=carryCode) (y:=y) (x:=replace x z v) (z:=z) (i:=shift i v)
    (g.taken v) carry_cost first _ (carry_act _)

theorem Trio.next (g : Trio x z y i) (a : Bool) :
    Pin (hop x z a) (z-612) (stage carryCode y) first (shift i a) := advance g a

theorem Trio.last (g : Trio x z y i) (a b : Bool) :
    Pin (pairRow x z a b) (z-1224) y first (shift (shift i a) b) := by
  have h := advance (g.next a) b
  rwa [show z-612-612=z-1224 by omega] at h

theorem Trio.write (g : Trio x z y i) (a b c : Bool) :
    Released (transfer x z a b c) (z-1224) y (word i a b c) :=
  (g.last a b).taken c

theorem Trio.tail (g : Trio x z y i) (a b : Bool) :
    hop x z a (z-612)=second i ∧ pairRow x z a b (z-1224)=third i := by
  have e : first (shift i a)=second i ∧ first (shift (shift i a) b)=third i :=
    (by decide : ∀j : Value, ∀u v : Bool, first (shift j u)=second j ∧
      first (shift (shift j u) v)=third j) i a b
  exact ⟨(g.next a).value.trans e.1,(g.last a b).value.trans e.2⟩

theorem Trio.firstRow (g : Trio x z y i) :
    hop x z (first i)=run x 1326 := by rw [hop,g.same]

theorem Trio.secondRow (g : Trio x z y i) :
    pairRow x z (first i) (second i)=run x 2652 := by
  have h := (g.next (first i)).same
  rw [show first (shift i (first i))=second i from (rotated i).1] at h
  rw [pairRow,hop,h,g.firstRow,←run_add]

theorem Trio.pins (g : Trio x z y i) : Display x z i := by
  rw [Display,←g.firstRow,←g.secondRow]
  exact ⟨g.value,g.tail _ _⟩

theorem Trio.natural (g : Trio x z y i) :
    transfer x z (first i) (second i) (third i)=run x 2652 := by
  have h := (g.last (first i) (second i)).same
  have a : first (shift (shift i (first i)) (second i))=third i :=
    (by decide : ∀j : Value,first (shift (shift j (first j)) (second j))=third j) i
  rw [a] at h
  rw [transfer,h,g.secondRow]

theorem Trio.release (g : Trio x z y i) :
    Released (run x 2652) (z-1224) y i := by
  have h := g.write (first i) (second i) (third i)
  have e : word i (first i) (second i) (third i)=i :=
    (by decide : ∀j : Value,word j (first j) (second j) (third j)=j) i
  rwa [g.natural,e] at h

theorem Released.close {x : Row} (g : Released x 518 (Seven.close y) i) :
    Packet (run x 1107) y i := by
  have h := Held.step (a:=exitCode) (y:=y) g
  rw [exit_cost,exit_act] at h
  have e : frame (view (run x 93) (518-50)) 78=run x 1107 := by
    funext j
    rw [frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [e] at h

end Rule30.HiddenTile.Holly.Home.Radix.Seven

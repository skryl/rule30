import Rule30.DoubleTapePentSerialAddReader

/-!
One arithmetic column. At the midpoint, three specified raw sites
encode the first sum digit, its outgoing carry and the second incoming
carry simultaneously. Editing that sum on its first appearance changes
the second sum in every case.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
open Two.Feedback Routing.Op
open Five.Add (Column)
open Five.Guarded (after_after)
set_option Elab.async false

def mid (u : Column) (q : Register) := Front.act 0 (!u.x) (packet q)
def flipX (u : Column) : Column := ⟨!u.x,u.y⟩
def flipY (u : Column) : Column := ⟨u.x,!u.y⟩

theorem truth (u : Column) (q : Register) :
    (!u.x ^^ Front.active (packet q))=half u q ∧
    (!u.y ^^ Front.active (mid u q))=total u q ∧
    Reader.answer (total u q) (mid u q)=packet (next u q) ∧
    total (flipX u) q=(!total u q) ∧ total (flipY u) q=(!total u q) := by
  rcases u with ⟨a,b⟩
  decide +revert +kernel

def saved (x : Row) := (x 5 && !x 2) ^^ x 7
def sent (x : Row) := x 2 && !x 7
def kept (x : Row) := x 7

theorem registers {x y : Row} {u : Column} {q : Register} (a : Five.Held x y (mid u q)) :
    saved x=half u q ∧ sent x=left (next u q) ∧ kept x=right q := by
  have p : (Five.packet (mid u q)).testBit 2=x 2 := a.data 2 (by decide)
  have r : (Five.packet (mid u q)).testBit 5=x 5 := a.data 5 (by decide)
  have z : (Five.packet (mid u q)).testBit 7=x 7 := a.data 7 (by decide)
  rw [saved,sent,kept,←p,←r,←z]
  clear p r z a x y
  rcases u with ⟨v,w⟩
  decide +revert +kernel

structure Layout where
  a : Nat
  b : Nat

namespace Layout
def g (l : Layout) := Front.distance l.a 0
def h (l : Layout) := Front.distance l.b 0
def ticks (l : Layout) := 158+l.g+l.h
def cells (l : Layout) := 230+2*l.g+2*l.h
def drift (l : Layout) := 72+l.g+l.h
def cost (l : Layout) := l.ticks+10*l.drift
def first (l : Layout) (u : Column) : Front.Cell := ⟨l.a,0,!u.x⟩
def second (l : Layout) (u : Column) := Reader.cell l.b (!u.y)
def lowerTape (l : Layout) (u : Column) (y : Row) := Reader.make l.b (!u.y) y
def supply (l : Layout) (u : Column) (y : Row) := (l.first u).make (l.lowerTape u y)
def startX (l : Layout) (x : Row) := (Recurrent.frame x 1) (-2-2*(l.g:Int))
def writeX (l : Layout) (x : Row) := Five.Guarded.after x (14+l.g) (20+2*l.g)
def middle (l : Layout) (x : Row) := Five.Guarded.after x (66+l.g) (96+2*l.g)
def startY (l : Layout) (x : Row) := (Recurrent.frame (l.middle x) 1) (-2-2*(l.h:Int))
def writeY (l : Layout) (x : Row) := Five.Guarded.after x (80+l.g+l.h) (116+2*l.g+2*l.h)
def finish (l : Layout) (x : Row) := Five.Guarded.after x l.ticks l.cells

variable {l : Layout} {u : Column} {x y : Row} {q : Register} {n : Nat}

theorem lengths (l : Layout) : l.cells=l.ticks+l.drift ∧ l.cost=966+44*(l.a+l.b) := by
  unfold cells cost ticks drift g h Front.distance Front.initial
  change _ ∧ (158+(4+0+4*l.a)+(4+0+4*l.b)+10*(72+(4+0+4*l.a)+(4+0+4*l.b)))=_
  omega

theorem preserve (l : Layout) (u : Column) (e : Pins x n y) :
    Pins (l.supply u x) (l.cells+n) (l.supply u y) := by
  rw [show l.cells+n=(l.first u).cells+(134+2*Front.distance l.b 0+n)
    by change 230+2*l.g+2*l.h+n=96+2*l.g+(134+2*l.h+n);omega]
  exact (l.first u).preserve (Reader.preserve _ _ e)

def Ready (l : Layout) (u : Column) (x y : Row) (q : Register) :=
  Five.Held x (l.supply u y) (packet q)

def Halfway (l : Layout) (u : Column) (x y : Row) (q : Register) :=
  Five.Held x (l.lowerTape u y) (mid u q)

theorem Ready.left (a : l.Ready u x y q) :
    l.startX x=(!u.x) ∧ l.writeX x (-1)=half u q ∧ l.Halfway u (l.middle x) y q := by
  have z : Five.Held x ((l.first u).make (l.lowerTape u y)) (packet q) := a
  have e := Front.Cell.pin z
  rw [Front.Cell.written_eq] at e
  exact ⟨(Front.spacing z).1,e.trans (truth u q).1,(Front.Cell.trace z).answer⟩

theorem Halfway.right (a : l.Halfway u x y q) :
    Recurrent.frame x 1 (-2-2*(l.h:Int))=(!u.y) ∧
    (l.second u).written x (-1)=total u q ∧
    Five.Held (Recurrent.frame ((l.second u).written x) 6) y (packet (next u q)) := by
  have z : Five.Held x (Reader.make l.b (!u.y) y) (mid u q) := a
  have r := Reader.receive z
  rw [(truth u q).2.1,(truth u q).2.2.1] at r
  exact ⟨(Reader.spacing z).1,(Reader.pin z).trans (truth u q).2.1,r⟩

theorem writeY_eq (l : Layout) (u : Column) (x : Row) :
    (l.second u).written (l.middle x)=l.writeY x := by
  rw [Front.Cell.written_eq,middle,after_after,writeY]
  change Five.Guarded.after x (66+l.g+(14+l.h)) (96+2*l.g+(20+2*l.h))=_
  rw [show 66+l.g+(14+l.h)=80+l.g+l.h by omega,
    show 96+2*l.g+(20+2*l.h)=116+2*l.g+2*l.h by omega]

theorem finish_eq (l : Layout) (x : Row) :
    Recurrent.frame (l.writeY x) 6=l.finish x := by
  rw [writeY,Three.Cards.recurrent_after,after_after,finish]
  rw [show 80+l.g+l.h+13*6=l.ticks by unfold ticks;omega,
    show 116+2*l.g+2*l.h+19*6=l.cells by unfold cells;omega]

structure Trace (l : Layout) (u : Column) (x y : Row) (q : Register) : Prop where
  xBit : l.startX x=(!u.x)
  raised : l.writeX x (-1)=half u q
  live : l.Halfway u (l.middle x) y q
  registers : saved (l.middle x)=half u q ∧ sent (l.middle x)=left (next u q) ∧
    kept (l.middle x)=right q
  yBit : l.startY x=(!u.y)
  added : l.writeY x (-1)=total u q
  done : Five.Held (l.finish x) y (packet (next u q))

theorem Ready.trace (a : l.Ready u x y q) : l.Trace u x y q := by
  obtain ⟨p,r,z⟩ := a.left
  have b := z.right
  rw [writeY_eq,finish_eq] at b
  exact ⟨p,r,z,SerialAdd.registers (u:=u) (q:=q) z,b.1,b.2.1,b.2.2⟩

def editX (l : Layout) (x : Row) := Recurrent.toggle (l.writeX x) (-1)
def editY (l : Layout) (x : Row) := Recurrent.toggle (l.writeY x) (-1)

theorem Ready.edit_left (a : l.Ready u x y q) :
    l.Halfway (flipX u) (Recurrent.frame (l.editX x) 4) y q := by
  have z : Five.Held x ((l.first u).make (l.lowerTape u y)) (packet q) := a
  have b := Front.Cell.switched z
  rw [Front.Cell.edit,Front.Cell.written_eq] at b
  exact b

theorem Ready.edit_right (a : l.Ready u x y q) :
    Five.Held (Recurrent.frame (l.editY x) 6) y (packet (next (flipY u) q)) := by
  have z : Five.Held (l.middle x) (Reader.make l.b (!u.y) y) (mid (flipY u) q) := a.left.2.2
  have b := Reader.switched z
  change Five.Held (Recurrent.frame ((l.second u).edit (l.middle x)) 6) y
    (Reader.answer (!(flipY u).y ^^ Front.active (mid (flipY u) q)) (mid (flipY u) q)) at b
  rw [Front.Cell.edit,writeY_eq,(truth (flipY u) q).2.1,(truth (flipY u) q).2.2.1] at b
  exact b

theorem Ready.influence (a : l.Ready u x y q) :
    let z := (l.second u).written (Recurrent.frame (l.editX x) 4)
    z (-1)=(!(l.writeY x (-1))) ∧ Five.Held (Recurrent.frame z 6) y (packet (next (flipX u) q)) := by
  have b := a.edit_left.right
  rw [a.trace.added,←(truth u q).2.2.2.1]
  exact b.2

end Layout
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd

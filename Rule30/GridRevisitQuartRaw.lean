import Rule30.GridRevisitQuartSupply

/-!
A nine-cell block with only two variable bits. All four values can
be entered and left under common controls. The recovery theorem allows
arbitrary eastern continuations including old work from prior visits.
-/
namespace Rule30.Grid.Revisit.Quart.Raw
open HiddenTile
open Fir (view)
open Ivy.Bud (Stored)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Ruler (frame)

def bits (s : State) := 259+64*(s.val.testBit 1).toNat+128*(s.val.testBit 0).toNat
def source (s : State) : Holly.Value := [3,6,7,5][s.val]!
def stage (s : State) : Holly.Phase := [0,3,1,4][s.val]!
def next : Holly.Code := [1,0,0,0,2,0,0,0,0,0,0,0]
def spins := [327684,327684,327684]
def clock (r : Nat) := (13 >>> (2*r))%4

def At (x : Row) (s : State) (y : Row) := Stored x y 9 (bits s)

def plan (s : State) : Two.Feedback.Control.Dense.Steps := [
  [(11,"33331"),(11,"33133"),(12,"33331")],
  [(10,"33331"),(10,"31333"),(12,"33133")],
  [(11,"33331"),(12,"13333"),(13,"33331")],
  [(10,"33331"),(11,"33331"),(14,"33313")]][s.val]!

def unpack (y : Row) := Holly.batch spins (Holly.load next y)
def pack (y : Row) : Row := fun i =>
  if i< -9 then Restart.under clock (-5) 4 (view y 5) i
  else (137:Nat).testBit (i+9).toNat

def edit (x : Row) (s : State) : Row := fun i =>
  if i=6 then s.val.testBit 1 else if i=7 then s.val.testBit 0 else x i

variable {x y : Row} {s : State}

theorem At.read (a : At x s y) :
    x 6=s.val.testBit 1 ∧ x 7=s.val.testBit 0 := by
  have p := (by decide : ∀s : State,(bits s).testBit 6=s.val.testBit 1 ∧
      (bits s).testBit 7=s.val.testBit 0) s
  exact ⟨(a.word 6 (by decide)).symm.trans p.1,(a.word 7 (by decide)).symm.trans p.2⟩

theorem At.editable (a : At x s y) (r : State) : At (edit x r) r y := by
  constructor
  · intro i hi
    rw [edit,if_neg (by omega),if_neg (by omega)]
    exact a.base i hi
  intro i hi
  have p := (by decide +kernel : ∀s r : State, ∀i : Fin 9,
    (bits r).testBit i.val=(if (i.val:Int)=6 then r.val.testBit 1
      else if (i.val:Int)=7 then r.val.testBit 0 else (bits s).testBit i.val)) s r ⟨i,hi⟩
  rw [edit,←a.word i hi,←Int.natCast_zero,←Int.natCast_add]
  simpa using p

theorem safe : spins.all Holly.guard=true := by
  have a := Holly.safe 0
  change (Holly.guard 327684 && true)=true at a
  have h : Holly.guard 327684=true := by simpa using a
  simp [spins,h]

set_option maxRecDepth 8000
set_option maxHeartbeats 7000000

private theorem checked (s : State) :
    Ivy.Bud.check (Holly.width (stage s)) (Holly.data (stage s)) spins (plan s) 9 (bits s)=true := by
  decide +revert +kernel

private theorem first (h : At x s (Holly.batch spins y)) :
    Holly.Held (Recurrent.frame x 3) y (stage s) :=
  Holly.route safe h (checked s)

theorem At.opened (a : At x s (unpack y)) :
    Quart.At (view (run x 273) (-126)) s y := by
  unfold unpack at a
  have b := Holly.Held.step (a:=next) (y:=y) (first a)
  rw [←Recurrent.frame_add,(by decide : ∀s : State,
    Holly.apply next (stage s)=Holly.entry (entry s)) s] at b
  have e : Recurrent.frame x (3+Holly.cost next)=view (run x 273) (-126) := by
    funext i
    rw [Recurrent.frame,view,show (3+Holly.cost next)=21 by decide,
        show i-6*↑(21:Nat)= -126+i by omega]
  rwa [e] at b

private theorem command (l : LeftEq x (pack y)) : Has x (-9) 9 137 := by
  intro i hi
  rw [l _ (by omega),pack,if_neg (by omega),show (-9+(↑i:Int)+9).toNat=i by omega]

theorem closed (a : Holly.Packet x (pack y) (source s)) :
    At (view (run x 4) (-5)) s y := by
  have h := command a.base
  have w : 8≤Holly.width (Holly.entry (source s)) :=
    (by decide : ∀s : State,8≤Holly.width (Holly.entry (source s))) s
  have b : Has x (-9+↑(9:Nat)) 8 (Holly.data (Holly.entry (source s))) := by
    rw [show (-9+↑(9:Nat):Int)=0 by omega]
    exact fun i hi => a.word i (by omega)
  have q := (h.append b).after (m:=9) 4 (by decide)
  have k := q.replace (m:=9) (b:=bits s) (by decide)
    ((by decide : ∀s : State,Rule30.Packet.agree 9 (Rule30.Packet.evolve
      (Plan.Packed.join 1 9 137 (Holly.data (Holly.entry (source s)))) 4) (bits s)=true) s)
  have p := Restart.realized (x:=x) (t:=0) (j:= -5) (d:=4) (c:=clock) (y:=view y 5) (by
    intro i hi
    rw [run,a.base _ (by omega),pack,if_pos (by omega)]) (by
    intro t ht
    rw [Nat.zero_add,show (-5:Int)-↑(4:Nat)-↑(0:Nat)= -9 by omega]
    have d := h.after (m:=2) t (by omega)
    have e := d.replace (m:=2) (b:=clock t) (by decide)
      ((by decide : ∀r : Fin 4,Rule30.Packet.agree 2 (Rule30.Packet.evolve 137 r)
          (clock r)=true) ⟨t,ht⟩)
    intro i hi
    rw [frame,show (-9+(↑i:Int)+↑t)= -9+↑t+↑i by omega]
    exact (e i hi).symm)
  rw [Nat.zero_add] at p
  constructor
  · intro i hi
    rw [view,p _ (by omega),view,show (5:Int)+(-5+i)=i by omega]
  intro i hi
  rw [view,show (-5:Int)+(0+↑i)= -9+↑(4:Nat)+↑i by omega]
  exact k i hi

end Rule30.Grid.Revisit.Quart.Raw

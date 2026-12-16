import Rule30.DrumEastLampStreamProgram

/-! Interleaving independent input pins, computed writes and waits on
a single ordinary orbit. Each new input appears on the eastern port,
then on the front pin two slots later, with the previous record read
in between. An independent one-cell comparison tests the path. -/
namespace Rule30.DrumEast.Lamp.Stream
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (shift shifted)
open EdgeTrain (put)
open Roll (atSame)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def cell (x : Row) (k : Nat) (i : Int) := run x (39*k) (-12-18*(k:Int)+i)

def changed (x : Row) (k : Nat) (v : Bool) :=
  put (run x (39*k)) (-1-18*(k:Int)) v

def laterPin (y : Row) (k m : Nat) := run y (39*(m-k)) (-1-18*(m:Int))

theorem pinCell (x : Row) (k : Nat) : Penta.Tern.pin x k=cell x k 11 := by
  rw [Penta.Tern.pin,Penta.Tern.frame,cell]
  exact atSame rfl (by omega)

variable (p : Program) (a b : Bool) (tail : Row) (j : Nat)

theorem grid (d : Nat) (i : Int) :
    frame (frame (base p a b tail) (3*phase p j)) (3*d) i=
      cell (row p a b tail) (phase p j+d) i := by
  rw [← frame_add,frame,cell,row,shifted]
  exact atSame (by omega) (by omega)

theorem pin :
    Penta.Tern.pin (row p a b tail) (phase p j+15)=(state p a b j).1 := by
  rw [pinCell,← grid]
  exact (active p a b tail j).pin

theorem lamp :
    Penta.Tern.lamp (row p a b tail) (phase p j+17)=(state p a b j).1 := by
  have e := (active p a b tail j).emit
  rw [← frame_add] at e
  unfold frame at e
  rw [translate,← run_add] at e
  rw [Penta.Tern.lamp,row,shifted]
  exact Eq.trans (atSame (by omega) (by omega)) e

theorem inputPin {c f : Bool} (e : (p j).1=.supply c f) :
    Penta.Tern.pin (row p a b tail) (phase p j+110)=c := by
  rw [pinCell,← grid]
  exact (active p a b tail j).fresh e

theorem feedback :
    let x := row p a b tail
    let k := phase p j
    let pending := (state p a b j).2
    let w := effect (p j).1 (Penta.Tern.lamp x (k+17)) pending
    cell x (k+193) 517=w ∧ cell x (k+220) 518=w ∧
    Penta.Tern.pin x (phase p (j+1)+15)=pending ∧ Penta.Tern.pin x (phase p (j+2)+15)=w := by
  dsimp only
  rw [lamp,← grid,← grid,pin,pin]
  have h := active p a b tail j
  exact ⟨h.port,h.stored,rfl,rfl⟩

theorem fresh {c f : Bool} (e : (p j).1=.supply c f) :
    let x := row p a b tail
    let k := phase p j
    Penta.Tern.pin x (k+110)=c ∧ cell x (k+193) 517=xor c f ∧ cell x (k+220) 518=xor c f ∧
    Penta.Tern.pin x (phase p (j+1)+15)=(state p a b j).2 ∧
    Penta.Tern.pin x (phase p (j+2)+15)=xor c f := by
  have h := feedback p a b tail j
  dsimp only at h
  rw [e,effect] at h
  exact ⟨inputPin p a b tail j e,h⟩

theorem dataStream (data : Nat → Bool) (waits : Nat → Nat) :
    let q : Program := fun i => (.supply (data i) false,waits i)
    let x := row q a b tail
    Penta.Tern.pin x (phase q j+110)=data j ∧
    Penta.Tern.pin x (phase q (j+2)+15)=data j ∧
    Penta.Tern.lamp x (phase q (j+2)+17)=data j := by
  let q : Program := fun i => (.supply (data i) false,waits i)
  have e := fresh q a b tail j (c:=data j) (f:=false) rfl
  have u := lamp q a b tail (j+2)
  have v : (state q a b (j+2)).1=xor (data j) false := rfl
  exact ⟨e.1,e.2.2.2.2.trans (Bool.xor_false _),u.trans (v.trans (Bool.xor_false _))⟩

theorem intervention (v : Bool) :
    put (frame (frame (base p a b tail) (3*phase p j)) 330) 11 v=
      shift (changed (row p a b tail) (phase p j+110) v) (12+18*((phase p j:Int)+110)) := by
  funext i
  rw [put,show 330=3*110 by rfl,grid,cell,shift,changed,put]
  split <;> split
  · rfl
  · omega
  · omega
  exact atSame rfl (by omega)

theorem replacePin {m : Mode} {c f : Bool} (e : (p j).1=feed m c f) (v : Bool) :
    let z := output m f (state p a b j).1 (state p a b j).2 v
    let y := changed (row p a b tail) (phase p j+110) v
    run y 3237 (-12-18*((phase p j:Int)+193)+517)=z ∧
    laterPin y (phase p j+110) (phase p (j+1)+15)=(state p a b j).2 ∧
    laterPin y (phase p j+110) (phase p (j+2)+15)=z := by
  obtain ⟨d,u⟩ := (active p a b tail j).write e v
  have r := u.pin
  have s := u.advance.pin
  rw [intervention,frame,shifted] at d
  rw [intervention,← frame_add,frame,shifted] at r
  rw [intervention,← frame_add,← frame_add,frame,shifted] at s
  dsimp only [laterPin]
  refine ⟨Eq.trans ?_ d,Eq.trans ?_ r,Eq.trans ?_ s⟩
  · exact atSame (by omega) (by omega)
  · rw [phase]
    exact atSame (by omega) (by omega)
  rw [phase,phase]
  exact atSame (by omega) (by omega)

theorem diagnostic {c f : Bool} (e : (p j).1=.supply c f) (v : Bool) :
    let y := changed (row p a b tail) (phase p j+110) v
    run y 3237 (-12-18*((phase p j:Int)+193)+517)=xor v f ∧
    laterPin y (phase p j+110) (phase p (j+1)+15)=(state p a b j).2 ∧
    laterPin y (phase p j+110) (phase p (j+2)+15)=xor v f :=
  replacePin p a b tail j (m:=.copy) (c:=c) (f:=f) e v

end Rule30.DrumEast.Lamp.Stream

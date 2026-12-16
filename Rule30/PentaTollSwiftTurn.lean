import Rule30.PentaTollSwiftKey

/-! Fit the new headers into full Toll turns. The destination
may depend on both incoming bits. -/
namespace Rule30.Penta.Toll.Swift.Key
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Device Held)
open Chart (Pair Label)
open Station.Mode (left)
set_option Elab.async false
variable {x y : Row} {k : Key} {p : Pair} {d : Label}

def list (k : Key) := k.seq++left.tape
def image (k : Key) (p : Pair) := left.action (k.result p)
def table (k : Key) (d : Label) := fun s => d (Chart.decode k.image s)
def endTape (k : Key) (d : Label) (y : Row) :=
  Splice.Signal.loadMap (k.table d) (Gate.tail (skew (skew (skew y))))

theorem lengths (k : Key) : k.list.length=9 := rfl
theorem protectedKey (k : Key) : k.list.all Dense.safe=true := by
  rw [list,List.all_append,k.safe,left.safe];rfl

theorem valid (k : Key) : Chart.Valid k.image := by
  rintro ⟨_|_,_|_⟩ <;> cases k <;> decide +kernel

theorem header (h : Held x (Dense.load k.list y) (k.addr p)) :
    run x 5 (-1)=k.early p ∧ run x 8 (-1)=k.late p ∧
    Held (Recurrent.frame x 9) y (k.image p) := by
  rw [list,Device.tape_append] at h
  obtain ⟨r,l⟩ := read (k:=k) (p:=p) h
  have g := left.run (through (k:=k) (p:=p) h)
  rw [←Recurrent.frame_add] at g
  exact ⟨r,l,g⟩

def slot (k : Key) (d : Label) : Slot where
  load y := Dense.load k.list (k.endTape d y)
  guard := by
    intro x y n h
    have t := Dense.pins Gate.pad.safe (skewPins (skewPins (skewPins h)))
    rw [Gate.padCost] at t
    have e := Dense.pins k.protectedKey (Gate.protectedMap (k.table d) t)
    rw [k.lengths] at e
    rw [show 14912+n=19*9+(190+(19*760+(37+(37+(37+n))))) by omega]
    exact e

theorem retains (h : Held x (k.endTape d y) (k.image p)) :
    Held (drift x 10088 (-4653)) y (d p) := by
  have a := Splice.Signal.mapRun (f:=k.table d) (y:=Gate.tail (skew (skew (skew y)))) h
  rw [table,k.valid,frame] at a
  have q := triple (Gate.waitFor a)
  rw [more,more] at q
  exact q

theorem carries (k : Key) (d : Label) (p : Pair) : Carries (k.slot d) (k.addr p) (d p) := by
  intro x y h
  have a := header (k:=k) (p:=p) (y:=k.endTape d y) h
  have q := retains (k:=k) (p:=p) (d:=d) (y:=y) a.2.2
  rw [frame,more] at q
  exact q

theorem lamps (h : Held x ((k.slot d).load y) (k.addr p)) :
    run x 5 (-1)=k.early p ∧ run x 8 (-1)=k.late p := by
  have a := header (k:=k) (p:=p) (y:=k.endTape d y) h
  exact ⟨a.1,a.2.1⟩

end Rule30.Penta.Toll.Swift.Key

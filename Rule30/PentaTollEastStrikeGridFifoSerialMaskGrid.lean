import Rule30.PentaTollEastStrikeGridFifoSerialForced

/-! Mount the recoded source on the very same west, with the same
presence register and stationary detector. The active-data mismatch
holds without comparing either the marker or the history suffix. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 720

def patch (u : Word) := (Weave.input u).headD false ::
    (Dispatch.digits 56 0 ++ packed u ++ [true])

theorem layout (u v h : Word) (q : Nat) :
    machine.step (Frame.text 56 q (Weave.input u++v) h)=
    Frame.header 56 q (Weave.input u++v).head? ++ (packed u ++
      scan .fresh (Frame.letters v++false::h)) := by
  rw [Frame.text,header _ _ (Frame.sizeHeader _ _ _),Frame.body,Frame.add,List.append_assoc,raw]

theorem coded (u : Word) :
    encode (Weave.input u)=Frame.header 56 0 (Weave.input u).head? ++ (packed u ++ [true,true]) := by
  have a := layout u [] [true] 0
  rw [List.append_nil] at a
  exact a

theorem start (u : Word) (e : Weave.input u≠[]) :
    Grid.initial (patch u)=encode (Weave.input u) := by
  rw [coded,Frame.header]
  have b : (Weave.input u).head?=some ((Weave.input u).headD false) := by
    obtain ⟨j,v,h⟩ := List.exists_cons_of_ne_nil e
    rw [h]
    rfl
  rw [b]
  change Frame.packet _ ++ ((Dispatch.digits 56 0 ++ packed u ++ [true])++[true])=_
  rw [List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem initial (f : Relay.Rule) (u : Word) (e : Weave.input u≠[]) :
    Window.Tape (Grid.seed f (patch u)) (encode (Weave.input u)) := by
  rw [←start u e]
  exact Grid.installed f _

theorem inside {x : Row} {u v w : Word} (l : w.length=64)
    (h : Window.Slice x 0 (w++(packed u++v))) :
    Window.Slice x 64 (u.flatMap block) := by
  rw [←List.append_assoc] at h
  have a := Front.middle h
  rw [l] at a
  exact a

theorem written {x : Row} {u : Word}
    (h : Window.Slice x 0 (encode (Weave.input u))) :
    Window.Slice x 64 (u.flatMap block) := by
  rw [coded] at h
  exact inside (Frame.sizeHeader _ _ _) h

theorem next {x : Row} {u : Word}
    (h : Window.Slice x 0 (compiler.step (encode (Weave.input u)))) :
    Window.Slice x 64 (u.flatMap block) := by
  obtain ⟨v,g,e⟩ := Front.firstData (Weave.input u)
  rw [encode,one,e,layout] at h
  exact inside (Frame.sizeHeader _ _ _) h

theorem different : block true≠block false := by
  intro e
  have d := congrArg (fun w : Word => w[0]?) e
  change some false=some true at d
  contradiction

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem mounted (f : Relay.Rule) :
    Window.Tape (Grid.seed f (patch (Edge.source p s))) (encode (Track.Fixed.input p s)) :=
  initial f _ (Front.present p s)

theorem blocked {x : Row} (h : Window.Slice x 0 (encode (Weave.input (Edge.source p s)))) :
    ¬Window.Slice (run x 1572864) 64 ((Edge.source p s).flatMap block) :=
  Edge.wall p s (a:=64) (b:=64) block ((blockSize true).trans (blockSize false).symm)
    different (written h) (by decide) (by decide)

theorem dataBarrier (f : Relay.Rule) :
    ¬Window.Slice (Grid.row f (patch (Edge.source p s)) 1) 64 ((Edge.source p s).flatMap block) := by
  rw [Grid.row,Grid.raw,show 524288*(3*1)=1572864 by decide]
  apply blocked
  exact (mounted p s f).data

theorem mismatch (f : Relay.Rule) :
    Grid.tape f (patch (Edge.source p s)) 1 ≠
      iterateSource compiler.step (encode (Track.Fixed.input p s)) 1 := by
  intro e
  have h := (Grid.physical f (patch (Edge.source p s)) 1).data
  rw [e,iterateSource,iterateSource,Edge.input] at h
  exact dataBarrier p s f (next (u:=Edge.source p s) h)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask

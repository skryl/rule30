import Rule30.PentaTollEastStrikeGridFifoSerialCompile

/-! Fixed counter source in the same binary serial language,
with a 56-bit phase field and the same 8-cell presence packet,
physical initial east word, and growth rate as the Grid. This is
a source theorem. It does not identify the two transition functions. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front
open DoubleRelay.Bobbin
open Track.Fixed (source input)
open Frame
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 720

theorem fit (p : CTS.Program) (u : p.size=8)
    (l : ((List.ofFn p.rules).map List.length).sum≤55653601027071032) :
    Frame.period p≤2^56 := by
  unfold Frame.period
  exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq u) l) (by decide +kernel)

theorem space : Frame.period source≤2^56 :=
  fit source Track.Fixed.eight Track.Fixed.size_bound

def table := Frame.compile source 56 space

theorem width : table.machine.memory.width≤139 := table.width

theorem starts : table.cell 0=some false := by
  have a (P : Word) : (Frame.block (Track.Shape.table P) 0 8)[0]?.getD none=some false := rfl
  exact a Track.Fixed.P

theorem first (w : Word) :
    ∃g,table.machine.step (table.encode w)=text 56 (table.index 1) (Frame.act (some false) w) g := by
  rw [Frame.Table.encode,table.next _ _ _ table.positive,starts]
  exact ⟨_,rfl⟩

def patch (w : Word) :=
  w.headD false :: (Dispatch.digits 56 0 ++ letters w ++ [false])

theorem same (w : Word) (h : w≠[]) : Grid.initial (patch w)=table.encode w := by
  obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil h
  change Frame.packet (some a)++((Dispatch.digits 56 0 ++ letters (a::w) ++ [false]) ++ [true])=
    (Frame.packet (some a)++ Dispatch.digits 56 0)++ (letters (a::w)++ [false,true])
  rw [List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem installed (f : Relay.Rule) (w : Word) (h : w≠[]) :
    Window.Tape (Grid.seed f (patch w)) (table.encode w) := by
  rw [←same w h]
  exact Grid.installed f _

theorem lockstep (f : Relay.Rule) (w : Word) (h : w≠[]) (k : Nat) :
    (Grid.tape f (patch w) k).length=(iterateSource table.machine.step (table.encode w) k).length := by
  have a := (table.run w k).2
  have b := Grid.length f (patch w) k
  have c := (table.run w 0).2
  change (table.encode w).length=_ at c
  rw [←same w h,Grid.size,Nat.mul_zero,Nat.add_zero] at c
  rw [a,b,c]

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem present : input p s≠[] := by
  have g (x : Nat) : Track.Fixed.tape x≠[] := by
    rw [Track.Fixed.tape,Track.Binary.input,Ne,Weave.empty,Track.Binary.word]
    exact Track.Alphabet.nonempty _ _
      (Track.Alphabet.represents _ _ (Weave.Counter.Small.present _))
  exact g _

theorem universal :
    Halts table.machine.step Serial.halted (table.encode (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Frame.correct space (input p s)).trans (Track.Fixed.correct p s)

theorem reduction (f : Relay.Rule)
    (h : ∀k,Serial.halted (Grid.tape f (patch (input p s)) k) ↔
      Serial.halted (iterateSource table.machine.step (table.encode (input p s)) k)) :
    Plate.alarm.eventually (Grid.seed f (patch (input p s))) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←Grid.correct,←universal]
  exact exists_congr h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front

import Rule30.PentaTollEastStrikeGridFifoSerialSpacer

/-! The first conditional push keeps the old data in place.
On the universal Fixed inputs, that would preserve a periodic strip
whose return is impossible in the available time. Histories, west
controllers and exterior cells are arbitrary. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 740

theorem firstData (w : Word) :
    ∃v g,table.machine.step (table.encode w)=Frame.text 56 (table.index 1) (w++v) g := by
  obtain ⟨g,h⟩ := first w
  cases w with
  | nil => exact ⟨[],g,h⟩
  | cons b w => exact ⟨Frame.push b false,g,h⟩

theorem prior {x : Row} {w u : Word} {n : Nat} (e : w=u++gap n)
    (a : Window.Slice x 0 (table.encode w)) :
    Ring.Strip x (64+2*(u.length:Int)) (16*n) := by
  apply inside 0 n u [] [true]
  rw [List.append_nil,←e]
  exact a

theorem conflict {x : Row} {w u : Word} {n t : Nat} (e : w=u++gap n)
    (a : Window.Slice x 0 (table.encode w)) (l : 0<t) (v : 2*t+16≤16*n) :
    ¬Window.Slice (run x t) 0 (table.machine.step (table.encode w)) := by
  intro b
  obtain ⟨z,g,r⟩ := firstData w
  rw [r,e] at b
  exact Ring.blocked (prior e a) l v (inside (table.index 1) n u z g b)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem delay {x : Row} {t : Nat}
    (a : Window.Slice x 0 (table.encode (Track.Fixed.input p s))) (l : 0<t)
    (b : Window.Slice (run x t) 0 (table.machine.step (table.encode (Track.Fixed.input p s)))) :
    301989864<t := by
  obtain ⟨u,e⟩ := suffix p s
  exact Nat.lt_of_not_ge (fun v => conflict e a l (by omega) b)

theorem mismatch (f : Relay.Rule) :
    Grid.tape f (patch (Track.Fixed.input p s)) 1 ≠
      iterateSource table.machine.step (table.encode (Track.Fixed.input p s)) 1 := by
  intro e
  have b := (Grid.physical f (patch (Track.Fixed.input p s)) 1).data
  rw [e] at b
  have r := delay p s (t:=1572864) (installed f _ (present p s)).data (by decide) b
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Front

import Rule30.BobbinLogicReturnBroadcastSort
import Rule30.BobbinLogicReturnRaceScriptResult
import Rule30.ForwardLoomBobbinDuetReset

/-! At cursor four the ones before the latest sender circulate
unchanged to the rear. The same binary tag run therefore starts
the selected program with the whole register in one place. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast
open Reel (ticks ticks_add)
set_option Elab.async false

variable {x : Nat} {s : State} {u : Tape}

theorem Released.pass (h : Released x u s) : Duet.Reach s (Race.Merge.bank u x []) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  rw [List.append_assoc,Race.Merge.bank,List.append_nil]
  have a := Duet.partialPass (Duet.units i) (u++ticks 1 j)
  rw [Duet.feeds] at a
  rw [Nat.add_comm i j,ticks_add,←List.append_assoc u (ticks 1 j) (ticks 1 i)]
  exact a

theorem Released.start (h : Released x (Race.Merge.key u) s) : Duet.Reach s (Scale.start u x) :=
  h.pass.thenDo (Duet.Reach.full (Race.Merge.handoff _ _))

variable {xs ys : List Event} {e : Event} {f : Digit → Bool}

theorem binary (o : ordered (e::ys)) (a : xs.Perm (e::ys))
    (h : (endEvent e ys).code=Race.Merge.key u) :
    let w := literal xs
    ∃t, stamp w (time (endEvent e ys))≤t ∧
      Fifo.read w t=Scale.start u ((e::ys).foldl write 0) := by
  have d := loadNext o a
  rw [h] at d
  exact d.start _ _ (Fifo.exact ..)

theorem exhaustion (o : ordered (e::ys)) (a : xs.Perm (e::ys))
    (h : (endEvent e ys).code=Race.Merge.key u) :
    (∃t,HiddenTile.Ivy.Fifo.line source (literal xs) t=[]) ↔ drains (Scale.start u ((e::ys).foldl write 0)) := by
  obtain ⟨t,_,b⟩ := binary o a h
  rw [Duet.rest _ t,b]

theorem verdict (o : ordered (e::ys)) (a : xs.Perm (e::ys))
    (h : (endEvent e ys).code=Race.Merge.key (Race.trial f)) :
    (∃t,HiddenTile.Ivy.Fifo.line source (literal xs) t=[]) ↔ f (phase ((e::ys).foldl write 0))=true := by
  rw [exhaustion o a h,Depth.drop _ 21]
  exact (Race.test _ _).verdict

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Broadcast

import Rule30.ForwardLoomFeedPair

/-! Every prefix following a single promotion edit reaches the same
physical state indicators as an ordinary negative launcher. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Tape)
open Toggle (atSite)

theorem rerouted (u v : Tape) (m : Nat) :
    let i := positionAt u v m
    let y := run (edit (u++v) m) (delay m-promotion m+78*u.length)
    y (i+4)=decide (u.foldl Switch.act .third=.first) ∧
    y (i+2)=decide (u.foldl Switch.act .third=.third) := by
  obtain ⟨y,p,e⟩ := meeting (u++v) (delay m) (lost m)
  obtain ⟨z,q,f⟩ := Switch.process u p
  dsimp only [positionAt]
  rw [edit,row,placed,coord,
    edited _ (by omega) (relay m true) (by dsimp [delay,promotion,Toggle.due];omega)
      _ (by dsimp [tap,site];omega),board,Toggle.above _ _ _ _ (by
    simp only [Toggle.ray,deadline,List.length_append,atSite,site];omega),
    Toggle.above _ _ _ _ (by simp only [Toggle.ray,deadline,List.length_append,atSite,site];omega),
    run_add,e,f,Switch.load,Switch.fuse,if_neg (by omega),Switch.fuse,if_neg (by omega)]
  exact q.tag

theorem sameState (u v : Tape) (m : Nat) :
    let i := positionAt u v m
    let y := run (edit (u++v) m) (delay m-promotion m+78*u.length)
    let z := run (row (u++v) m false) (delay m+78*u.length)
    y (i+4)=z (i+4) ∧ y (i+2)=z (i+2) := by
  have a := rerouted u v m
  have b := observe u v m false
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

def source (m : Nat) (b : Bool) :=
  Halts CTS.next Relay.target.marked (Relay.start (Relay.tape m b))

theorem sourceBit (m : Nat) (b : Bool) : source m b ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨k,h⟩ => (Relay.endless m k).2 h) (by decide)
  exact iff_of_true ⟨_,(Relay.generated m).2.1⟩ rfl

theorem firstState (w : Tape) (m : Nat) (b : Bool) :
    let i := positionAt [] w m
    let y := run (row w m b) (delay m)
    (y (i+4)=true ↔ source m b) ∧ (y (i+2)=true ↔ ¬source m b) := by
  have h := observe [] w m b
  simp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil] at h
  dsimp only
  rw [h.1,h.2,sourceBit]
  cases b <;> decide

end Rule30.ForwardLoom.Feed

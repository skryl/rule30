import Rule30.ForwardLoomFeedCode

/-! A generated bit launches an arbitrary transducer. In a separate
diagnostic, changing one site of its earlier promotion puts the
whole subsequent computation on the other branch. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Switch (State Tape Command build applyTo)

def row (w : Tape) (m : Nat) (b : Bool) := (code w).row (Relay.tape m b)
def coord (w : Tape) (m : Nat) (i : Int) := i+143*↑(shifts w.length (delay m))
def edit (w : Tape) (m : Nat) :=
  Copy.flip (run (row w m true) (promotion m)) (coord w m (tap m))

theorem prelude (w : Tape) (m : Nat) (b : Bool) {t : Nat} (e : t≤delay m)
    (i : Int) (a : 8≤i) :
    run (row w m b) t (coord w m i)=run (Memory.raw m b) t i := by
  rw [row,placed,during w (by omega) (relay m b) e,coord,board,Toggle.join,
    if_neg (by dsimp [Toggle.ray];omega),interior,Switch.fuse,
    if_neg (by dsimp [cut,atSite,site];omega),Toggle.east,Int.add_sub_cancel]

theorem edge (w : Tape) (m : Nat) (b : Bool) :
    let i := coord w m (tap m)
    run (row w m b) (Relay.depth m+11) (i-1)=true ∧
    run (row w m b) (promotion m) i=false := by
  dsimp only
  rw [show coord w m (tap m)-1=coord w m (tap m-1) by dsimp [coord];omega,
    prelude _ _ _ (by dsimp [delay,Toggle.due];omega) _ (by dsimp [tap,site];omega),
    prelude _ _ _ (by dsimp [promotion,delay,Toggle.due];omega) _ (by dsimp [tap,site];omega),
    show tap m-1=47+104*↑(Relay.depth m) by dsimp [tap,site];omega,
    show tap m=48+104*↑(Relay.depth m) by dsimp [tap,site];omega]
  cases b
  · exact ⟨(Relay.rejected m).1,(Relay.rejected m).2.1⟩
  exact Relay.physical _

theorem ordinary (w : Tape) (m : Nat) (b : Bool) :
    Prefix.alarm.eventually (row w m b) ↔ w.foldl Switch.act (state b)=.first := by
  rw [row,placed]
  exact exact w (by omega) (relay m b)

theorem diagnostic (w : Tape) (m : Nat) :
    Prefix.alarm.eventually (edit w m) ↔ Prefix.alarm.eventually (row w m false) := by
  rw [ordinary,edit,row,placed,coord,
    edited w (by omega) (relay m true) (by dsimp [delay,promotion,Toggle.due];omega)
      _ (by dsimp [tap,site];omega)]
  exact exact w (by omega) (lost m)

theorem timing (w : Tape) (m : Nat) (b : Bool) :
    (w.foldl Switch.act (state b)=.first →
      first (row w m b) (deadline w.length (delay m) (delay m)+16)) ∧
    (w.foldl Switch.act (state b)≠.first → ¬rings (row w m b)) := by
  rw [row,placed]
  exact schedule w (by omega) (relay m b)

def positionAt (u v : Tape) (m : Nat) :=
  atSite (Switch.front (distance (u++v).length (delay m)) v)

theorem observe (u v : Tape) (m : Nat) (b : Bool) :
    let i := positionAt u v m
    let y := run (row (u++v) m b) (delay m+78*u.length)
    y (i+4)=decide (u.foldl Switch.act (state b)=.first) ∧
    y (i+2)=decide (u.foldl Switch.act (state b)=.third) := by
  obtain ⟨y,p,e⟩ := meeting (u++v) (delay m) (relay m b)
  obtain ⟨z,q,f⟩ := Switch.process u p
  dsimp only [positionAt]
  rw [row,placed,board,Toggle.above _ _ _ _ (by
    simp only [Toggle.ray,deadline,List.length_append,atSite,site];omega),
    Toggle.above _ _ _ _ (by simp only [Toggle.ray,deadline,List.length_append,atSite,site];omega),
    run_add,e,f,Switch.load,Switch.fuse,if_neg (by omega),Switch.fuse,if_neg (by omega)]
  exact q.tag

theorem routes (w : List Command) (m : Nat) :
    (∀ b, Prefix.alarm.eventually (row (build w) m b) ↔
      w.foldl applyTo (state b)=.first) ∧
    (Prefix.alarm.eventually (edit (build w) m) ↔ w.foldl applyTo .third=.first) := by
  constructor
  · intro b
    rw [ordinary,Switch.effect]
  rw [diagnostic,ordinary,Switch.effect]
  rfl

end Rule30.ForwardLoom.Feed

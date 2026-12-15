import Rule30.ForwardLoomFeedAlarm

/-! The initial patch is a lower controller and the unmodified
Relay patch. Its lower half depends on the raw operation list and
the length of the source input, without the launch state. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Switch (State Tape guide controller)
open Relay (tape depth)

def strip (w : Tape) (d : Nat) : Row := fun i =>
  if i≤Toggle.ray (deadline w.length d d) then Toggle.west (deadline w.length d d) i
  else guide (cut w.length d) (controller (distance w.length d) w) d i

theorem lower (w : Tape) {d : Nat} (hd : 0<d) {x : Row} {b : State}
    (h : Ready x d b) (i : Int) (e : i<9+143*↑(shifts w.length d)) :
    board w d d x i=strip w d i := by
  rw [board,Toggle.join,strip]
  split
  · rfl
  dsimp only [interior,Switch.fuse]
  split
  · rfl
  have r := h.1 0 hd (i-143*↑(shifts w.length d)) (by omega)
  rw [run,Nat.sub_zero] at r
  rw [(upper w d).common _ _ (by omega),Toggle.east,r,
    Toggle.plain,Switch.plate]
  apply same
  dsimp [cut,atSite,site]
  omega

theorem higher (w : Tape) (d : Nat) (x : Row) (i : Int) (e : 9+143*↑(shifts w.length d)≤i) :
    board w d d x i=x (i-143*↑(shifts w.length d)) := by
  rw [board,Toggle.join,if_neg (by dsimp [Toggle.ray];omega),interior,Switch.fuse,
    if_neg (by dsimp [cut,atSite,site];omega)]
  rfl

def pad (l d : Nat) := 143*(deadline l d d/4+1)
def origin (l d : Nat) : Int := 9-↑(pad l d)
def low (w : Tape) (d : Nat) :=
  List.ofFn fun i : Fin (pad w.length d+143*shifts w.length d) =>
    strip w d (origin w.length d+↑i.val)

def time (z : List Bool) := Toggle.due (z.length-1) 0

def code (w : Tape) : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start z := origin w.length (time z)
  data z := low w (time z) ++ Relay.code.data z

theorem width (w : Tape) (z : List Bool) :
    ((code w).data z).length=pad w.length (time z)+143*shifts w.length (time z)+
      Relay.size (z.length-1) := by
  simp only [code,low,Relay.code,List.length_append,List.length_ofFn]

private theorem plate (w : Tape) (z : List Bool) (i : Int) (hi : i<origin w.length (time z)) :
    Relay.code.left.read (origin w.length (time z)-i-1).toNat=strip w (time z) i := by
  rw [strip,if_pos (by dsimp [origin,pad] at hi;dsimp [Toggle.ray];omega),
    Toggle.below _ _ (by dsimp [origin,pad] at hi;omega),Toggle.plain]
  simp only [Relay.code,Rounds.left,Period.read,List.get_eq_getElem,
    List.length_ofFn,List.getElem_ofFn]
  apply same
  dsimp [origin,pad,deadline,distance,Switch.coast,time,Toggle.due] at *
  omega

theorem western (w : Tape) (z : List Bool) (i : Int) (hi : i<9+143*↑(shifts w.length (time z))) :
    (code w).row z i=strip w (time z) i := by
  rw [Encoding.row]
  by_cases l : i<origin w.length (time z)
  · rw [if_pos (show i<(code w).start z from l)]
    exact plate _ _ _ l
  rw [if_neg (show ¬i<(code w).start z from l)]
  simp only [code,List.length_append,low,List.length_ofFn,List.get_eq_getElem]
  dsimp [origin] at *
  rw [dif_pos (by omega),List.getElem_append_left (by rw [List.length_ofFn];omega),
    List.getElem_ofFn]
  dsimp only
  congr 1
  omega

theorem eastern (w : Tape) (z : List Bool) (i : Int) (hi : 9+143*↑(shifts w.length (time z))≤i) :
    (code w).row z i=Relay.code.row z (i-143*↑(shifts w.length (time z))) := by
  rw [Encoding.row,Encoding.row]
  simp only [code,origin,Relay.code,site,List.length_append,low,List.length_ofFn,
    List.get_eq_getElem]
  rw [if_neg (by omega),if_neg (by omega)]
  split
  · rw [dif_pos (by omega),List.getElem_append_right (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,List.length_ofFn]
    exact congrArg (Relay.install (z.length-1) (Relay.wire z)) (by omega)
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem placed (w : Tape) (m : Nat) (b : Bool) :
    (code w).row (tape m b)=board w (delay m) (delay m) (Memory.raw m b) := by
  have e : time (tape m b)=delay m := by rw [time,Relay.length,Nat.add_sub_cancel];rfl
  funext i
  by_cases q : i<9+143*↑(shifts w.length (time (tape m b)))
  · rw [western _ _ _ q,e,lower _ (by dsimp [delay,Toggle.due];omega) (relay m b) i (by rwa [e] at q)]
  rw [eastern _ _ _ (by omega),e,higher _ _ _ _ (by rw [e] at q;omega)]
  rfl

end Rule30.ForwardLoom.Feed

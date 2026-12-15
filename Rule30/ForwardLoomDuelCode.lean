import Rule30.ForwardLoomDuelLayout

/-! A finite patch with fixed tails and placement determined by
the two distances, address and supplied age. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open Focus.Path (seed)

variable {p : Program} (s : Layout p)

def left := site0 s.west s.ticks
def offset := shift s.east s.ticks (seed p) (s.address+1)
def width := (↑(Fast.raw p).length+2-s.offset-s.left).toNat

theorem initial (e : Nat) (i : Int) (l : s.tap-↑s.ticks≤i) :
    s.start e i=(seed p).row e (i+s.offset) := by
  have g : s.start e i=(Focus.age (seed p) e).x
      (i+shift s.east s.ticks (Focus.age (seed p) e) (s.address+1)) :=
    Duel.initial _ _ _ _ _ _ l
  rw [g,shift,Focus.location];rfl

theorem blank (e : Nat) (i : Int) (l : s.left+↑s.width≤i) : s.start e i=false := by
  have a : (seed p).tap (s.address+1)≤(seed p).d := by unfold Fast.Clock.tap;omega
  have g : (seed p).d≤↑(Fast.raw p).length+2 := (Focus.room _).1
  unfold width at l
  rw [initial _ _ _ (by
    unfold offset shift origin at l
    unfold tap;omega)]
  exact Focus.blank (seed p) _ (Focus.room _) _ _ (by omega)

theorem plate (e : Nat) : Base (s.start e) s.left 124 :=
  western _ _ _ _

def code (f : Word → Layout p) : Encoding where
  left := (ForwardLoom.Switch.code (fun _ => []) (fun _ => .third)).left
  right := Watched.code.right
  start a := (f a).left
  data a := List.ofFn fun i : Fin (f a).width =>
    (f a).start (launch 0 a) ((f a).left+↑i.val)

theorem encoded (f : Word → Layout p) (w : Word) :
    (code f).row w=(f w).start (launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [plate _ _ _ h]
    simp only [ForwardLoom.Switch.code,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).left+↑(i-(f w).left).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem installed (f : Word → Layout p) (w : Word) :
    (code f).row w=((f w).desk (launch 0 w)).x := encoded f w

end Rule30.ForwardLoom.Duel.Layout

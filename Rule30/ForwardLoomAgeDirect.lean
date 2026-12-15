import Rule30.ForwardLoomAgeOutput

/-! During inverse preparation use a zero continuation. The
boundary can use earlier rows, strictly before the selected tick. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Quick.Seven.Library.Steer.Back (repair)
open Switch.Probe (key)

def prep (j : Nat) (x : Row) : Nat → Row
  | 0 => key (number j) x
  | t+1 => repair x (t+1) (pin j-1) (key (number j) (fun _ => false))

theorem prepped (j : Nat) (x : Row) (t : Nat) : prep j x t=prior j x t := by
  cases t
  · rfl
  exact (dummy _ _ _ _).symm

namespace Layout
open Rotor.Front.Pair.Compass.Pulse (Word)
variable {p : CTS.Program}

def direct (s : Layout p) (e : Nat) :=
  let x : Row := fun i => (seed p).row e (i+s.offset)
  join (prep s.east x s.ticks) (due s.west s.ticks)

theorem matchesStart (s : Layout p) (e : Nat) : s.direct e=s.start e := by
  have a : (fun i => (seed p).row e (i+s.offset))=
      feed s.east s.ticks (Focus.age (seed p) e) (s.address+1) := by
    funext i
    rw [offset,feed,shift,shift,Focus.location]
    rfl
  dsimp only [direct]
  rw [a,prepped]
  rfl

def directCode (f : Word → Layout p) : Encoding where
  left := (ForwardLoom.Switch.code (fun _ => []) (fun _ => .third)).left
  right := Watched.code.right
  start a := (f a).left
  data a := List.ofFn fun i : Fin (f a).width =>
    (f a).direct (launch 0 a) ((f a).left+↑i.val)

theorem sameCode (f : Word → Layout p) : directCode f=code f := by
  have d : (@direct p)=(@start p) := funext fun s => funext fun e => s.matchesStart e
  rw [directCode,code,d]

end Layout
end Rule30.ForwardLoom.Duel

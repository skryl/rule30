import Rule30.ForwardLoomBraidBell110LatchResult

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Chime (key)
open Watched.Control.Motion.Vault (Ray.walk)

theorem top (a : Bool) : Fast.Top (seed a) 22 (Refrain.bits a) := by
  have w : seedBits a >>> 22=Refrain.bits a := by cases a <;> decide +kernel
  intro i
  rw [←w,Nat.testBit_shiftRight,seed,board,if_neg (by omega),if_neg (by omega),
    literal,show ((22:Int)+↑i).toNat=22+i by omega]

/-- Every cell above the seed glue has exactly the translated source orbit. -/
theorem sameSource (a : Bool) (t j : Nat) :
    Ruler.frame (seed a) t (22+↑j)=Ruler.frame (Link.seed a) t (13+↑j) :=
  ((top a).run t j).trans (((Link.top a).run t j).symm)

def firstFlag (a : Bool) (t : Nat) :=
  let x := Ruler.frame (seed a) t
  (x 52,x 51,x 49,x 46)

def nextFlag (a : Bool) (t : Nat) :=
  let x := Ruler.frame (seed a) t
  (x 45,x 38,x 37,x 34)

private theorem joinPair {α β : Type} {a a' : α} {b b' : β}
    (x : a=a') (y : b=b') : (a,b)=(a',b') := by rw [x,y]

theorem flags (i : Nat) :
    firstFlag true (2*i)=Link.firstFour i ∧ nextFlag true (2*i)=Link.nextFour i := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Link.taps
  simp only [firstFlag,nextFlag,Link.firstFour,Link.nextFour,a,b,c,d,e,f,g,h,Link.readAt]
  exact ⟨joinPair ((top true).run (2*i) 30)
    (joinPair ((top true).run (2*i) 29)
      (joinPair ((top true).run (2*i) 27) ((top true).run (2*i) 24))),
    joinPair ((top true).run (2*i) 23)
      (joinPair ((top true).run (2*i) 16)
        (joinPair ((top true).run (2*i) 15) ((top true).run (2*i) 12)))⟩

theorem generated :
    firstFlag true 0=(false,false,false,true) ∧ firstFlag true 170=key ∧
    firstFlag true 182=key ∧ nextFlag true 182=(true,false,false,true) ∧ nextFlag true 2878=key := by
  rw [(flags 0).1,(flags 85).1,(flags 91).1,(flags 91).2,(flags 1439).2]
  exact Link.writes

theorem marked (a : Bool) : (∃t,alarm (seed a) t) ↔ Refrain.marked a := by
  rw [Refrain.mark]
  exact (resultIff a).1

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch

import Rule30.CopperFugueInput

/-! A fixed forty-bit feedback word transports a valid transcript to the next complete terminal cycle. Appending it to an invalid transcript never repairs the error. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- A fixed five-tile loop. The forty bits are high at offsets 0, 10, 20 and 34. -/
def loop : Ticket :=
  [⟨[true,false,false,false,false,false,false,false],rfl⟩,
   ⟨[false,false,true,false,false,false,false,false],rfl⟩,
   ⟨[false,false,false,false,true,false,false,false],rfl⟩,
   ⟨[false,false,false,false,false,false,false,false],rfl⟩,
   ⟨[false,false,true,false,false,false,false,false],rfl⟩]

theorem closes (P : Word) : heads loop++terminal=terminal++records P loop := rfl

theorem feedback (P u : Word) (x : Ticket) :
    accepted P u (x++loop) ↔ accepted P u x := by
  rw [accepted,left,right,heads,records,List.flatMap_append,List.flatMap_append,List.append_assoc]
  change heads x++(heads loop++terminal)=u++(records P x++records P loop) ↔ _
  rw [closes,←List.append_assoc,←List.append_assoc]
  exact ⟨fun h => List.append_inj_left' h rfl, fun (h : left x=right P u x) =>
    congrArg (· ++ records P loop) h⟩

def extend (x : Ticket) : Nat → Ticket
  | 0 => x
  | i+1 => extend x i++loop

theorem advance (x : Ticket) (i : Nat) : rank (extend x i)=rank x+40*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold rank at ih ⊢
    rw [extend,List.length_append,show loop.length=5 from rfl]
    omega

theorem recurring (P u : Word) (x : Ticket) (i : Nat) :
    fires (board P u (extend x i)) ↔ fires (board P u x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [extend,decision,feedback,←decision,ih]

theorem onlyOne (x y : Ticket) (h : heads x=heads y) : x=y := by
  have f (z : Ticket) : read (heads z).length (heads z)=z := extract _ _ (by rw [size];omega)
  exact (f x).symm.trans (by rw [h,f])

end Rule30.Copper.Fugue

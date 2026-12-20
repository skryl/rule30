import Rule30.LampStopBorrowToggleContactOctetFieldRollNextGate

/-!
Two inverse preparations use one public silent reference.
All four actual input pairs share one western patch for each
scheduled test and continuation. No bits are changed at runtime.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 20000

open HiddenTile.Restart (under realized)
open HiddenTile (Strip)
open Rule30.LampStop.Borrow

def clock (c : Bool) (t : Nat) := Packet.evolve (top c) t % 4
def lower (c : Bool) (y : Row) := under (clock c) 81 81 (shift y (-80))
def duct (c : Bool) (k : Nat) (v : Row) : Row := fun i=>
  if i< -3 then under (drive c) 0 (date c k) (lower c v) (i-anchor c k) else true
def route (c : Bool) (k : Nat) (v : Row) (x y : Bool) :=
  passage (duct c k v) c k x y

theorem ready (c : Bool) (k : Nat) (v : Row) : Prepared (duct c k v) := ⟨rfl,rfl,rfl⟩

theorem before (c x y : Bool) (k : Nat) (v : Row) (i : Int) (l : i< -↑(date c k)) :
    route c k v x y i=under (drive c) 0 (date c k) (lower c v) i := by
  rw [route,passage,shift,board,if_pos (by unfold anchor;omega),duct,
    if_pos (by unfold anchor;omega),Int.add_sub_cancel]

private theorem old (c : Bool) (k t : Nat) (v : Row) (i : Int) (l : -3≤i) :
    frame (board (duct c k v) false true c c) t i=frame (reference c) t i := by
  apply Ruler.same (a:= -3) _ t i l
  intro j g
  simp only [reference,board,duct,if_neg (show ¬j< -3 by omega)]

private theorem forecast (c : Bool) (k t : Nat) (v : Row) :
    Strip (frame (route c k v c c) t) (-↑(date c k)) 2 (drive c t) := by
  intro i l
  rw [frame,route,passage,transport,shift,show -↑(date c k)+↑i+↑t+(anchor c k-↑t)= -3+↑i by
    unfold anchor;omega,old _ _ _ _ _ (by omega),drive]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem acquired (c : Bool) (k : Nat) (v : Row) (i : Int) (l : i<0) :
    Rule30.run (route c k v c c) (date c k) i=lower c v i := by
  have e := realized (t:=0) (j:=0) (d:=date c k) (x:=route c k v c c)
    (c:=drive c) (y:=lower c v)
    (fun r e=>before c c c k v r (by omega)) (fun r _=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact forecast c k r v) i l
  rw [Nat.zero_add] at e
  exact e

private theorem landing (x v : Row) (c : Bool) (q : Has x 0 224 (top c))
    (l : ∀i,i<(81:Int)-↑(81:Nat) → Rule30.run x 0 i=under (clock c) 81 81 (shift v (-80)) i) :
    Toggle.Fits (shift (Rule30.run x 81) 80) v := by
  intro i l'
  have e := realized (t:=0) (j:=81) (d:=81) (x:=x)
    (c:=clock c) (y:=shift v (-80))
    l (fun r a=>by
      rw [Nat.zero_add,show (81:Int)-↑(81:Nat)-↑(0:Nat)=0 by decide]
      intro j u
      have z := Dial.advance (b:=2) q r (by omega)
      rw [clock,show 4=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
      exact (z j u).symm) (i+80) (by omega)
  rw [Nat.zero_add,shift,show i+80+(-80)=i by omega] at e
  exact e

theorem transferred (c : Bool) (k : Nat) (v : Row) :
    Toggle.Fits (shift (Rule30.run (route c k v c c) (date c k+81)) 80) v := by
  rw [run_add]
  apply landing _ v c
  · exact launch (ready c k v) c k
  intro i l
  rw [Rule30.run]
  change _=lower c v i
  exact acquired c k v i (by omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After

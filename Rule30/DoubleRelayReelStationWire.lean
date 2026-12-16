import Rule30.DoubleRelayReelStationTrial

/-!
The cell at tick 12 is a causal input to the stationary return.
At either 101 or 111 a single toggle there switches the Holly launch,
reverses the returned A and preserves both B and the entire later supply.
-/
namespace Rule30.DoubleRelay.Reel.Station
open HiddenTile
open CyclicScan hiding first touched
open Packet Routing.Op
open Plan.Packed (join)
open Nand (first touched)
open Feed (Stream restore)
set_option Elab.async false

namespace Wire

def pair (b : Bool) : Nand.Pair := (true,!b)
def held (x y : Row) (h b : Bool) :=
  Holly.Held (Twin.after x 11 (-12)) (route h y) (phase (pair b))
def returned (x : Row) := run (touched x) 12216

private def size (b : Bool) := if b then 5 else 4
private def bits (b : Bool) := if b then 19 else 11

variable {x y : Row} {h b : Bool} {f : Stream} {i : Nat}

set_option maxHeartbeats 8000000 in
private theorem headTest (b : Bool) :
    Check 20 (join 1 12 95 (Feed.row (true,b) true)) 11 (size b) (bits b) 7 := by
  cases b <;> unfold Check <;> decide +kernel

private theorem head (g : Prepared x y (true,b) true h) :
    Has (first x) 0 (size b) (bits b) := by
  have a := checked ((Nand.command (y:=up.load (route h y)) g.base).append g.data)
    (headTest b) (by cases b <;> decide)
  intro i hi
  rw [a i hi,first]
  congr 1
  omega

private def full (b : Bool) (r : Nat) :=
  join 1 (23+size b) (join 1 23 3547574 (bits b)) r

set_option maxHeartbeats 8000000 in
private theorem test (b : Bool) (r : Fin 64) :
    agree (Holly.width (phase (pair b)))
      (evolve (evolve (full b r.val) 1 ^^^ (1 <<< 24)) 11)
      (Holly.data (phase (pair b)))=true := by
  decide +revert +kernel

private theorem shifted (x : Row) (i : Int) :
    run (Recurrent.toggle (run (first x) 1) 2) 11 i = run (touched x) 11 (i-1) := by
  have e : Recurrent.toggle (run (first x) 1) 2 = fun j => touched x (j-1) := by
    funext j
    unfold first touched
    rw [Recurrent.toggle,Recurrent.translate,←run_add,Recurrent.toggle]
    simp only [show (11:Nat)+1=12 by decide,show j-1=1 ↔ j=2 by omega]
  rw [e,Recurrent.translate]

theorem launch (g : Prepared x y (true,b) true h) : held (touched x) y h b := by
  constructor
  · have e : ∀j,j<1 → touched x j=run x 12 j := fun j l => if_neg (by omega)
    intro i hi
    refine Eq.trans ?_ (g.send.base i hi)
    rw [Twin.after,ForwardLoom.Braid.view,Four.leftSame e 11 _ (by omega),←run_add]
    rfl
  · have l : LeftEq (first x) (up.load (route h y)) :=
      Feed.sent (y:=up.load (route h y)) g.base g.data
    have k : Has (first x) (-23) 23 3547574 := (readied upSafe l).1
    obtain ⟨r,d⟩ := more (k.append (head g)) 6
    have a := Recurrent.changed (d.after (m:=27+size b) 1 (by omega)) 24
    rw [show (-23:Int)+↑(1:Nat)+↑(24:Nat)=2 by decide] at a
    have z := (a.after (m:=Holly.width (phase (pair b))) 11
      (by cases b <;> decide)).replace (Nat.le_refl _) (test b r)
    intro i hi
    rw [z i hi,shifted,Twin.after,ForwardLoom.Braid.view]
    congr 1
    omega

theorem restorePair (g : held x y h b) :
    LeftEq (run x 12216) y ∧ Feed.packet (run x 12216) (b,true) h := by
  have a := Shuttle.fly (d:=26) (y:=landing h y) g
  obtain ⟨l,d⟩ := lowered (p:=pair b) (y:=(restore h).load y) a
  have z := finished l d
  rw [Twin.combine,Twin.combine,Twin.combine,
    show Twin.after x (11+(Shuttle.travel 26+(8+15))) (-12+(↑(26:Nat)+( -3+ -11)))=run x 12216 by
      funext j;rw [Twin.after,ForwardLoom.Braid.view,show (-12:Int)+(↑(26:Nat)+( -3+ -11))+j=j by omega];rfl,
    show Nand.update (pair b)=(b,true) by cases b <;> decide] at z
  exact z

theorem written (g : Live x f i (true,b) true) :
    Live (returned x) f (i+1) (b,true) (f i) :=
  ⟨(restorePair (launch g.ready)).1,(restorePair (launch g.ready)).2⟩

theorem effect (g : Live x f i (true,b) true) :
    run x 12 1=b ∧ returned x 3≠run x period 3 ∧
    returned x 7=run x period 7 ∧ returned x 4=run x period 4 ∧
    LeftEq (returned x) (run x period) := by
  have a := (written g).data.read
  have z := g.next.data.read
  have e := g.ready.contact
  have t : Feed.update (true,b) true=(!b,true) := by cases b <;> rfl
  rw [t] at e z
  have r := congrArg Prod.fst a.1
  have s := congrArg Prod.fst z.1
  have c := congrArg Prod.snd a.1
  have d := congrArg Prod.snd z.1
  dsimp only [Nand.read] at r s c d
  rw [r,s,e]
  exact ⟨by cases b <;> rfl,by cases b <;> decide,
    c.trans d.symm,
    a.2.trans z.2.symm,(written g).west.trans g.next.west.symm⟩

end Wire
end Rule30.DoubleRelay.Reel.Station

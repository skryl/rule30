import Rule30.HiddenTileHollySixteenTenTagQuad

/-! The selected command consumes the active word and restores
the same stationary register, including its western continuation. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad
open Fir (view)
open Routing.Op (LeftEq)
open Ivy.Bud (Stored)
open Ruler (frame)
open Rule30.Packet (Has)
open Plan.Packed (join)
open Restart (under)

def feed (o : Op) (y : Row) : Row := fun j =>
  if j< -23 then under (clock o) (-7) 16 (view y 7) j else (command o).testBit (j+23).toNat
def receiver (o : Op) (y : Row) := batch (land o) (feed o (build 17 y))
def turn (o : Op) (y : Row) := Launch (arm 1070 (receiver o y))

variable {x y : Row} {o : Op} {r : Active} {i : State} {j : Int}

theorem transform (g : Stored x (feed o y) (width o r) (value o r)) :
    Stored (slide x) y (span o r) (stem o r) := by
  have h : Has (view x (-23)) 0 (23+width o r) (join 1 23 (command o) (value o r)) := by
    have e : Has (view x (-23)) 0 23 (command o) := by
      intro j l
      rw [view,g.base _ (by omega),feed,if_neg (by omega)]
      congr 1;omega
    apply e.append
    intro j l
    rw [view,show (-23:Int)+(0+↑(23:Nat)+↑j)=0+↑j by omega]
    exact g.word _ l
  obtain ⟨_,p⟩ := checked o r
  obtain ⟨u,v⟩ := confirm (Edge.begin h) p
  constructor
  · have z := Restart.realized (x:=x) (t:=0) (d:=16) (j:= -7) (c:=clock o)
      (y:=view y 7) (by
        intro j l;rw [run,g.base _ (by omega),feed,if_pos (by omega)]) (by
        intro t l k a
        have e := v _ l _ a
        rw [frame,Fir.view_run,view,clocks o r ⟨t,l⟩ ⟨k,a⟩] at e
        rw [Nat.zero_add,frame,←e]
        congr 1;omega)
    intro j l
    rw [slide,view,←Nat.zero_add 16,z _ (by omega),view]
    congr 1;omega
  intro j l
  rw [slide,view,u _ l,frame,Fir.view_run,view]
  congr 1;omega

theorem landed (g : Stored x (receiver o y) 38 (message (record r))) :
    Ready (final x) y (key (output o r)) := by
  have h := transform (receiptRoute (y:=feed o (build 17 y)) g)
  rw [←(finish o r).1] at h
  have q := Sixteen.route h (finish o r).2
  rw [(finish o r).1] at q
  rw [final,show 18=17+1 by decide,orbit_step]
  exact q

theorem launched (g : Present x (turn o y) i) :
    Launched (start x) 1070 i (receiver o y) := by
  have h := launch (y:=arm 1070 (receiver o y)) g
  exact ⟨by decide,h⟩

theorem returned (g : Present x (turn o y) (record r)) :
    Present (run x period) y (output o r) := by
  have e := (launched g).receive
  rw [←Ten.elapsed]
  exact landed ⟨e.1,e.2⟩

theorem same (o : Op) (l : j<0)
    (h : ∀u,j+13263≤u → u<0 → x u=y u) :
    turn o x j=turn o y j := by
  rw [turn,turn,Launch,Launch]
  apply Home.batchSame send outgoing l
  intro w p _
  change j+19*↑(1:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 1070
    intro u c d
    apply Home.batchSame (land o) (safe o) d
    intro v f g
    change u+19*↑(1:Nat)≤v at f
    rw [feed,feed]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b e
      rw [view,view]
      apply blockSame 17 (by omega)
      intro z r s
      exact h _ (by omega) s
    rfl
  rfl

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad

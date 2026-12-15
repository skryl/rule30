import Rule30.HiddenTileCurtainShort

/-!
A single pair of backgrounds and four literal input slots.
A shortfall in that word gives a real alarm. Otherwise every cycle
actually tests a fresh installed word. Each such cycle produces
the short alarm at the same location, including on a run where
the wider detector stays silent forever.
-/
namespace Rule30.HiddenTile.Curtain.Decoy
open Restart (Bits gap)
open Pace.Piece

theorem cover {x : Row} {bs : List Pace.Piece} (p : Printed x 7475 (padding 4++bs)) :
    Strip x 6730 734 goal := by
  obtain ⟨b,r,h⟩ := firstPads
  rw [h,List.append_assoc (shorts 13++[select b])] at p
  let z := copy 7475 (shorts 14)
  have q : Printed z 7475 (shorts 14) := printed _ _
  have f := shows q
  rw [split 13 (by decide)] at q
  intro i hi
  rw [shared p.trim q.trim _ (by rw [location];omega) (by unfold top;omega)]
  exact f _ hi

theorem portion {x : Row} {w : Bits} {k : Nat} (l : w.length=4)
    (h : Linked x k w) : Strip x 6730 734 goal := by
  obtain ⟨y,p,c⟩ := h
  rw [pieces,line,part,List.append_assoc,l,show size 4=7475 by rfl] at p
  intro i hi
  rw [c _ (by unfold port;omega)]
  exact cover p i hi

theorem enters {x : Row} {w : Bits} {k : Nat}
    (a : Track x 7475) (l : w.length=4) (h : Linked (run x 33733) k w) :
    Balance.detector.fires (run x 26956) :=
  (recover a (portion l h) (by decide) verified).2.2 (by decide)

def idle : Stream.Program := fun _ => ⟨[false,true,false,true],2⟩
def code := Stream.seed idle 1
def input (v : Bits) := Stream.input idle v

theorem ready (v : Bits) (l : v.length=4) :
    Stream.State (input v) (code.row v) :=
  Stream.ready (k:=0) (n:=1) (s:=idle) (by decide) rfl v l

theorem transition {x : Row} {v : Bits} (a : Stream.State (input v) x)
    (l : v.length=4) (h : 2≤v.count true) :
    Balance.detector.fires (run x 77888) ∧ Stream.State idle (run x 84665) := by
  have r := Stream.prepared a
  rw [show Stream.next (input v)=idle by rfl,show Stream.extent idle=7475 by decide,
    show (input v 0).word=v by rfl,show (input v 0).threshold=2 by rfl] at r
  have p := r.track h
  have b := r.restart h
  rw [l,show time 2 4=50932 by rfl] at p b
  rw [show gap 7475=33733 by rfl] at b
  have u : Stream.State idle (run x 84665) := by
    rw [Stream.State,show Stream.extent idle=7475 by decide]
    rw [show (50932:Nat)+33733=84665 by decide] at b
    exact b
  have g := (Stream.prepared u).high
  rw [show (84665:Nat)=50932+33733 by decide,run_add] at g
  have f := enters p rfl g
  rw [←run_add] at f
  exact ⟨f,u⟩

theorem recurring {x : Row} {v : Bits} (a : Stream.State (input v) x)
    (l : v.length=4) (h : 2≤v.count true) (n : Nat) :
    Balance.detector.fires (run x (84665*n+77888)) := by
  induction n generalizing x v with
  | zero => exact (transition a l h).1
  | succ n ih =>
    have f := (transition a l h).2
    have z : input [false,true,false,true]=idle := Stream.plain idle
    rw [←z] at f
    have g := ih f rfl (by decide)
    rw [←run_add,show 84665+(84665*n+77888)=84665*(n+1)+77888 by omega] at g
    exact g

theorem detects (v : Bits) (l : v.length=4) :
    detector.eventually (code.row v) ↔ v.count true<2 := by
  rw [Stream.detects (ready v l)]
  constructor
  · rintro ⟨_ | n,f⟩
    · exact f
    exact False.elim ((by decide : ¬([false,true,false,true].count true<2)) f)
  exact fun h => ⟨0,h⟩

theorem station (v : Bits) (l : v.length=4) (h : 2≤v.count true) :
    (∀ n, Balance.detector.fires (run (code.row v) (84665*n+77888))) ∧
    (∀ t, ¬detector.fires (run (code.row v) t)) := by
  exact ⟨recurring (ready v l) l h,fun t f => Nat.not_lt_of_ge h ((detects v l).mp ⟨t,f⟩)⟩

theorem reports (v : Bits) (l : v.length=4) (h : v.count true<2) :
    firstAt (code.row v) (arrival v) := by
  have r := (Stream.prepared (ready v l)).high
  change Linked (code.row v) 2 v at r
  exact ⟨r.hit h,fun _ f => Nat.le_of_not_gt fun u => r.early h u f⟩

end Rule30.HiddenTile.Curtain.Decoy

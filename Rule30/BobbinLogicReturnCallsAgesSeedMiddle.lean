import Rule30.BobbinLogicReturnCallsAgesSeedLast

/-! No free choices of echo controls or active middle words remain
once the last words have been recovered. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
open HiddenTile.Ivy.Fifo (Word)
open Tail
open Action (below)
set_option Elab.async false
set_option maxRecDepth 12000

variable {p : CTS.Program} {d : Tail.Plan p} {i j : Fin p.size} {e : Bool}

def switch (t : Tape) := below t (outlet false false)

theorem switch_eq {w : Bool → Word} {f : Bool → Program} {c : Block} {u : Program}
    (g : Valid false w c f u) : switch c.test.last=packed u 3 := (g.1 false).2.2

def echoAt (j : Fin p.size) (w : Tape) (i : Fin p.size) :=
  echoTest (switch (lastAt (p:=p) j w i false))

theorem echo_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) :
    echoAt (p:=p) j (seed d j) i=(d.moving i).test := by
  rw [echoAt,last_eq h ne,activeLast,switch_eq ((h i).2 false)]
  exact recover (h i).1

def trim (n : Nat) (u : Tape) := u.take (u.length-n)

theorem trim_append (u v : Tape) : trim v.length (u++v)=u := by
  rw [trim,List.length_append,Nat.add_sub_cancel,List.take_left]

def firstMiddle (j : Fin p.size) (w : Tape) (i : Fin p.size) :=
  trim (3+(lastAt (p:=p) j w i true).length) (switch (echoAt (p:=p) j w i).last)

theorem firstMiddle_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) :
    firstMiddle (p:=p) j (seed d j) i=(d.active i true).test.middle := by
  rw [firstMiddle,last_eq h ne,activeLast,echo_eq h ne,switch_eq (h i).1,packed,
    List.append_assoc]
  have r := trim_append (d.active i true).test.middle
    (Reel.ticks 2 3++(d.active i true).test.last)
  rw [List.length_append,Reel.ticks_size] at r
  exact r

def bodyMiddle (u : Tape) := below u (output true 0)

def afterMiddle (i : Fin p.size) (b : Bool) (u : Tape) :=
  let w := pushed (rule (p.rules i))
  trim (payload w b) (below (bodyMiddle u) (output b (Tail.cost w)))

theorem nextMiddle (h : Closed d) (i : Fin p.size) (e b : Bool) :
    afterMiddle (p:=p) i b (d.active i e).test.middle=
      (d.active (Tail.advance p i) (following p i e b)).test.middle := by
  have a := (h i).2 e
  have g : bodyMiddle (d.active i e).test.middle=(d.active i e).data.middle :=
    (a.1 true).1.2
  let w := pushed (rule (p.rules i))
  let t := (d.active (Tail.advance p i) (following p i e b)).test.middle
  have f : below (d.active i e).data.middle (output b (Tail.cost w))=
    t ++ Reel.ticks 2 (payload w b) := (a.2 b).1.2
  change trim (payload w b) (below (bodyMiddle (d.active i e).test.middle)
    (output b (Tail.cost w)))=t
  rw [g,f]
  have m := trim_append t (Reel.ticks 2 (payload w b))
  rw [Reel.ticks_size] at m
  exact m

def middleAt (j : Fin p.size) (w : Tape) (i : Fin p.size) (e : Bool) :=
  if e then firstMiddle (p:=p) j w i else
    route (p:=p) (Tail.advance p j) i (fun k => afterMiddle (p:=p) k false)
      (afterMiddle (p:=p) j true (firstMiddle (p:=p) j w j))

theorem middle_eq (h : Closed d) (ne : p.rules j≠[]) (i : Fin p.size) (e : Bool) :
    middleAt (p:=p) j (seed d j) i e=(d.active i e).test.middle := by
  cases e
  · rw [middleAt,if_neg (by decide),firstMiddle_eq h ne,nextMiddle h,
      show following p j true true=false by simp [following,rule,ne]]
    apply reaches (g:=fun k => (d.active k false).test.middle)
    intro k
    have a := nextMiddle h k false false
    simpa only [following,Bool.false_and] using a
  exact firstMiddle_eq h ne i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed

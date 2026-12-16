import Rule30.CyclicScanHubReport

/-! A one-site intervention at either or both writes continues through the
remaining Duet, Bus and Relay stages to the very same physical receiver. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def writes (y : Nat → Row) (t : Nat) (j : Int) (a c : Bool) :=
  let z := Meter.splice y (t+2) (Duet.change (y (t+2)) j a)
  Meter.splice z (t+9) (Duet.change (z (t+9)) j c)

def Board.prepend (v : Board) (p : List Bool) : Board := {v with pins:=p++v.pins}

variable {x : Row} {s n t : Nat} {b d e p : Bool} {y : Nat → Row} {v : Board}

theorem Entry.close (h : Entry x (v.origin n) (v.slots n b) d) :
    Entry (run x (v.done 0)) (Choice.portAt n) (Choice.target n b)
      (!(fold v.rounds (v.result d))) :=
  (Entry.relay (x:=x) (s:=0) h).arrive

theorem Report.writes (r : Report y s n b e) (date : s=t+9+v.done 0)
    (actual : y (t+2)=run (y t) 2)
    (h : Entry (y t) (v.origin n+7) (Duet.lay (v.origin n+7) p (v.slots n b)) d)
    (a c : Bool) :
    Report (Hub.writes y t (v.origin n) a c) s n b
      (!(fold v.rounds (v.result ((d ^^ (p ^^ a)) ^^ c)))) := by
  let z := Duet.change (y (t+2)) (v.origin n) a
  let w := Meter.splice y (t+2) z
  have q : Entry (run z 7) (v.origin n) (v.slots n b) (d ^^ (p ^^ a)) := by
    have f := (Duet.Entry.switch h a).next (by rw [Int.add_sub_cancel,v.guarded])
    rw [Int.add_sub_cancel] at f
    have g := Duet.Entry.transfer h a
    rw [Int.add_sub_cancel] at g
    rw [show z=run (Duet.change (y t) (v.origin n+7-9) a) 2 by
      unfold z;rw [actual,g],←run_add]
    exact f
  have middle : Report w s n b (!(fold v.rounds (v.result (d ^^ (p ^^ a))))) :=
    r.amend (k:=7+v.done 0) (by omega) (by rw [run_add];exact q.close)
  have live : Entry (w (t+9)) (v.origin n) (v.slots n b) (d ^^ (p ^^ a)) := by
    unfold w
    rw [show t+9=t+2+7 by omega,Meter.splice.right]
    exact q
  exact middle.amend date (Entry.close (Duet.change.apply live c))

theorem Entry.advance {u : List Bool}
    (h : Entry x ((v.prepend (u++[p])).origin n) ((v.prepend (u++[p])).slots n b) d) :
    Entry (run x (9*u.length)) (v.origin n+7)
      (Duet.lay (v.origin n+7) p (v.slots n b)) (Duet.fold u d) := by
  let j := (v.prepend (u++[p])).origin n
  have l : j-7*↑u.length=v.origin n+7 := by
    unfold j Board.origin Board.prepend Board.entry
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have a : Duet.Entry x j (Duet.prepare j (u++p::v.pins) (v.stage n b)) d := by
    change Duet.Entry x j (Duet.prepare j ((u++[p])++v.pins) (v.stage n b)) d at h
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h
    exact h
  have q := a.prefix (by
    rw [List.length_append,List.length_cons,show j-7*↑(u.length+(v.pins.length+1))-1=
      v.origin n-7*↑v.pins.length-1 by omega]
    exact v.ready _ _)
  dsimp only [Duet.prepare] at q
  rw [l,Int.add_sub_cancel] at q
  exact q

theorem rewrite (r : Nat) (v : Board) (b : Bool) (w : Input)
    (u : List Bool) (p a c : Bool) :
    let full := v.prepend (u++[p])
    let t := Gate.stage w.length+9*u.length
    let n := count r w.length full
    let z := writes (run (seed r full b w)) t (v.origin n) a c
    let d := (Duet.fold u (Gate.survives w) ^^ (p ^^ a)) ^^ c
    Report z (full.done (Gate.stage w.length)) n b (!(fold v.rounds (v.result d))) := by
  dsimp only
  apply (report r _ b w).writes
  · unfold Board.prepend Board.done Board.startAt
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · exact run_add _ _ _
  rw [run_add]
  exact Entry.advance (handoff _ _ _ _)

end Rule30.CyclicScan.Hub

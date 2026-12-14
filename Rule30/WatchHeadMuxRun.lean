import Rule30.WatchHeadMuxTape

/-!
Each handoff occurs 16 ordinary forward ticks after the previous one.
The whole unread half-line at a launch is a function of the unconsumed
cards alone. An edited handoff has the same invariant.
-/
namespace Rule30.HeadMux
open PhaseReader PhaseReader.Memory.Route Strip

def card (ds : List Card) (n : Nat) := current (ds.drop n)
def address (p : Bool) (ds : List Card) : Nat → Bool
  | 0 => p
  | n+1 => next (card ds n) (address p ds n)

def board (x : Row) (n : Nat) : Row := atSite (front x (16*n)) (-24*n)
def packet (x : Row) (n : Nat) : Row := view (board x n) 12

structure Loaded (x : Row) (p : Bool) (ds : List Card) : Prop where
  marker : Address x p
  rest : Same x (tape ds) 0

structure Active (x : Row) (a b p : Bool) (ds : List Card) : Prop where
  stored : Stored x a b p
  rest : Same (front x 4) (tape ds) 0

variable {x : Row} {p a b : Bool} {ds : List Card}

theorem start (p : Bool) (ds : List Card) : Loaded (seed p ds) p ds := by
  constructor
  · intro i hi
    change i<2 at hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> cases p <;> rfl
  · exact fun i hi => if_pos hi

theorem board_zero (x : Row) : board x 0 = x := by
  funext i
  simp [board,atSite,front,run]

theorem board_succ (x : Row) (n : Nat) : board x (n+1) = view (board x n) 16 := by
  rw [board,view,board,Connect.local_eq,←combine,show 16*(n+1)=16*n+16 by omega]
  funext i
  rw [atSite,atSite,atSite]
  congr 1
  omega

theorem packet_end (x : Row) (n : Nat) : front (packet x n) 4 = board x (n+1) := by
  rw [board_succ,show 16=12+4 by decide,view_add]
  rfl

theorem Active.consume (h : Active x a b p ds) :
    Loaded (front x 4) (choose a b p) ds :=
  ⟨h.stored.emit,h.rest⟩

theorem Active.edit (h : Active x a b p ds) (u v q : Bool) :
    Active (put x u v q) u v q ds := by
  have g := h.stored.guard
  exact ⟨g.put _ _ _,fun i hi => ((g.emit u v q).2 i hi).symm.trans (h.rest i hi)⟩

theorem Loaded.send (h : Loaded x p ds) :
    Active (view x 12) (writeA (current ds).a p) (writeB (current ds).b p) p ds.tail := by
  obtain ⟨c,s⟩ := supply h.rest
  refine ⟨written c h.marker,?_⟩
  rw [←view_add,show 12+4=16 by decide,view_end _ (current ds)]
  exact s

/-- In this comparison only the address at tick 11 is changed.
The new address controls both writes and survives into the read. -/
theorem Loaded.switch (h : Loaded x p ds) (q : Bool) :
    Active (front (switchAt (view x 11) q) 1)
      (writeA (current ds).a q) (writeB (current ds).b q) q ds.tail := by
  obtain ⟨c,_⟩ := supply h.rest
  obtain ⟨w,s⟩ := (preload c h.marker).swap q
  rw [←view_add,show 11+1=12 by decide] at s
  have u := h.send.stored.guard.shield w.guard s
  exact ⟨w,fun i hi => (u i hi).symm.trans (h.send.rest i hi)⟩

theorem Loaded.step (h : Loaded x p ds) :
    Loaded (view x 16) (next (current ds) p) ds.tail := by
  rw [show 16=12+4 by decide,view_add]
  exact h.send.consume

theorem Loaded.run (h : Loaded x p ds) (n : Nat) :
    Loaded (board x n) (address p ds n) (ds.drop n) := by
  induction n with
  | zero => simpa only [board_zero,address,List.drop_zero] using h
  | succ n ih =>
    rw [board_succ,address,card]
    simpa only [List.tail_drop] using ih.step

theorem visit (p : Bool) (ds : List Card) (n : Nat) :
    Active (packet (seed p ds) n)
      (writeA (card ds n).a (address p ds n))
      (writeB (card ds n).b (address p ds n))
      (address p ds n) (ds.drop (n+1)) := by
  simpa only [packet,card,List.tail_drop] using ((start p ds).run n).send

theorem physical (x : Row) (n t : Nat) (i : Int) :
    view (board x n) t i = run x (16*n+t) (i+t-24-8*n) := by
  rw [view,board,Connect.local_eq,←combine,atSite,atSite,front]
  congr 1
  omega

/-- Both data values are on the same rays at the start, nine ticks
later, and after the conditional rewrite. -/
theorem observe (p : Bool) (ds : List Card) (n : Nat) :
    let x := seed p ds
    let d := card ds n
    let q := address p ds n
    run x (16*n) (-17-8*n) = d.a ∧ run x (16*n) (-19-8*n) = d.b ∧
    run x (16*n+9) (-8-8*n) = d.a ∧ run x (16*n+9) (-10-8*n) = d.b ∧
    run x (16*n+11) (-6-8*n) = q ∧
    run x (16*n+12) (-5-8*n) = writeA d.a q ∧
    run x (16*n+12) (-7-8*n) = writeB d.b q ∧
    run x (16*n+12) (-6-8*n) = q ∧
    run x (16*n+16) (-7-8*n) = address p ds (n+1) := by
  have h := (start p ds).run n
  have c := (supply h.rest).1
  have e := old c
  have f := reread c h.marker
  have g := (preload c h.marker).read.2.1
  have w := (visit p ds n).stored.read
  have r := h.step.marker.read.2
  unfold reads at e f w
  unfold packet at w
  simp only [physical] at e f g w r
  exact ⟨e.1,e.2,f.1,f.2,g,w.1.1,w.1.2,w.2,r⟩

theorem default_step (p : Bool) {n : Nat} (h : ds.length ≤ n) :
    address p ds (n+1) = !address p ds n := by
  rw [address,card,List.drop_eq_nil_of_le h,selected]
  cases address p ds n <;> rfl

theorem unbounded (p : Bool) (ds : List Card) (t : Nat) :
    ∃ n, t<16*n ∧ address p ds n ≠ address p ds (n+1) := by
  refine ⟨t+ds.length+1,by omega,?_⟩
  rw [default_step _ (n:=t+ds.length+1) (by omega)]
  cases address p ds (t+ds.length+1) <;> decide

end Rule30.HeadMux

import Rule30.Quad.CommandRelayProgram
import Rule30.Quad.CommandReloadSteps

/-!
Only the two raw inputs vary. They appear at the stationary gate on
two separate launches, are both recorded beyond the initial data,
and give the first joint answer to be archived.
-/
namespace Rule30.Quad.Command.Relay
open Stream
open Compact (Suffix)

def node0 (p q : Bool) := run (initial p q) 5984
def node1 (p q : Bool) := run (node0 p q) l0.span
def node2 (p q : Bool) := run (node1 p q) l1.span
def node3 (p q : Bool) := run (node2 p q) l2.span
def node4 (p q : Bool) := run (node3 p q) l3.span

def half (p q : Bool) := fast .set (fast .imply (Pair.entry p q))
def bank (p q : Bool) := fast .set (fast .imply (half p q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem entry : ∀ p q,
    (half p q).testBit 6=q ∧
    (bank p q).testBit 1080=p ∧ (bank p q).testBit 536=q ∧
    (a0 p q).testBit 5=false ∧ (a0 p q).testBit 6=Pair.nand p q := by decide +kernel

theorem agrees (p q b c : Bool) (i : Int) (a : i≠7) (d : i≠8) :
    initial p q i=initial b c i := by
  rw [initial,initial,seed,seed]
  split
  · rfl
  rename_i e
  have k := Pair.agrees p q b c i a d
  rw [Pair.initial,Pair.initial,seed,seed,if_neg e,if_neg e] at k
  exact k

variable (p q : Bool)

theorem begin :
    Input (initial p q) (wire prelude (wire links P.wire)) true ∧
    Suffix (initial p q) 1 (Pair.entry p q) := by
  have h : Input (initial p q) P.wire true := prepared _ _ _
  rw [cyclic,schedule,linked] at h
  exact ⟨h,suffix _ _ _⟩

private theorem copied {x : Row} {v : Motion.Tape} {b : Bool}
    (h : Input x (controller .imply v) true) (e : x 7=b) :
    run x 8 1=b := by
  rw [h.run8.2,e]
  rfl

theorem sources :
    let x := initial p q
    x 7=p ∧ x 8=q ∧ run x 8 1=p ∧ run x 544 7=q ∧ run x 552 1=q ∧
    run x 1088 1081=p ∧ run x 1088 537=q := by
  obtain ⟨h,s⟩ := begin p q
  rw [prelude,linked] at h
  simp only [wire] at h
  have z : initial p q 7=p ∧ initial p q 8=q := Pair.pair _ _
  have m := entry p q
  have t := h.round.round
  have w := h.round.fast (h.fast s)
  rw [←run_add] at t w
  have u : run (initial p q) 544 7=q := (w 6).symm.trans m.1
  have a : run (initial p q) 8 1=p := copied h z.1
  have b : run (run (initial p q) 544) 8 1=q := copied t u
  have k := t.round.fast (t.fast w)
  rw [←run_add,←run_add] at k
  rw [←run_add] at b
  exact ⟨z.1,z.2,a,u,b,(k 1080).symm.trans m.2.1,(k 536).symm.trans m.2.2.1⟩

theorem launch :
    Launch (node0 p q) (wire links P.wire) (a0 p q) (Pair.nand p q) := by
  obtain ⟨h,s⟩ := begin p q
  obtain ⟨b,k⟩ := passage h
  have z := packed h s
  have t : prelude.length*272=5984 := rfl
  rw [t] at z k
  have u := (entry p q).2.2.2
  have g : run (initial p q) 5984 6=false := (z 5).symm.trans u.1
  have d : run (initial p q) 5984 7=Pair.nand p q := (z 6).symm.trans u.2
  have l := k.data
  rw [g] at l
  have e := congrArg Bool.not l
  rw [Bool.not_false,Bool.not_not] at e
  subst b
  refine ⟨⟨_,k⟩,z,?_⟩
  rw [links,linked,Link.script,linked,Link.put,wire] at k
  exact copied k d

end Rule30.Quad.Command.Relay

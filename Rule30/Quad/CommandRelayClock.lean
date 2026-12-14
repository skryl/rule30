import Rule30.Quad.CommandRelayStart

/-!
A fixed local watch singles out the last answer of the program.
In particular it also works on continuations started after the
first storage event.
-/
namespace Rule30.Quad.Command.Relay
open Stream

theorem add (Q : Program) (m n : Nat) : current (current Q m) n=current Q (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current,ih,Nat.add_succ,current]

theorem command (Q : Program) (i : Nat) (lt : i<Q.ops.length) :
    Q.ops[i]?=some (current Q i).op := by
  induction i generalizing Q with
  | zero => rfl
  | succ i ih =>
    rw [Program.ops,List.length_cons] at lt
    rw [Recall.later,Program.ops,List.getElem?_cons_succ]
    have h := ih Q.rotate (by rw [Q.turned,List.length_append];omega)
    rw [Q.turned,List.getElem?_append_left (by omega)] at h
    exact h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem only : ∀ i : Fin 290, P.ops[i.val]?=some Op.erase ↔ i.val=288 :=
  by decide +kernel

theorem unique (i : Nat) (lt : i<290) :
    (current P i).op=Op.erase ↔ i=288 := by
  have z : P.ops[i]?=some Op.erase ↔ i=288 := only ⟨i,lt⟩
  rwa [command _ _ (by rw [count];exact lt),Option.some.injEq] at z

variable {x : Row} {m : Nat} {p : Bool}

theorem watchAt (hm : m≤287) (h : Input x (current P m).wire p) (t : Nat)
    (lt : t+m*272<78880) :
    Pair.detector.fires (run x t) ↔
      t+m*272=78336 ∧ run x ((287-m)*272+8) 1=false := by
  have f := (computer h (287-m)).2
  rw [result] at f
  rw [Pair.detector,timed h]
  constructor
  · rintro ⟨n,rfl,a,b⟩
    rw [add,unique _ (by omega)] at a
    rw [show n=287-m+1 by omega] at b
    exact ⟨by omega,f.symm.trans b⟩
  rintro ⟨e,b⟩
  refine ⟨287-m+1,by omega,?_,f.trans b⟩
  rw [add,unique _ (by omega)]
  omega

theorem monitor (h : Input x P.wire p) (t : Nat) (lt : t<78880) :
    Pair.detector.fires (run x t) ↔ t=78336 ∧ run x 78072 1=false :=
  watchAt (m:=0) (by decide) h t lt

theorem close (h : Input x (wire finish P.wire) p) :
    Input (run x 816) P.wire true := by
  simp only [finish,wire] at h
  have k := h.round.round.round
  rw [←run_add,←run_add] at k
  exact k

def before := prelude++l0.script++l1.script++l2.script++l3.script

theorem round (h : Input x P.wire p) :
    Input (run x 78880) P.wire true := by
  rw [cyclic,show P.ops=before++finish by rfl,linked] at h
  obtain ⟨_,k⟩ := passage h
  have z := close k
  rw [←run_add,show before.length*272+816=78880 by decide +kernel] at z
  exact z

theorem cycles (h : Input x P.wire true) (n : Nat) :
    Input (run x (n*78880)) P.wire true := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.succ_mul,run_add]
    exact round ih

end Rule30.Quad.Command.Relay

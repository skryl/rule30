import Rule30.BobbinRelayRailTwinPhase

/-! Extend a forward pulse train beyond the known incoming endpoint.
The comparison is made at the same physical tick on the two cuts. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

structure Ready (x : Tape) (n : Nat) (p : Trace) (d : Nat) (a : Trace) : Prop where
  length : p.length=15
  incoming : At x n p
  train : trace (steps x d) n d=past p d
  mark : Future (steps x d) n a

structure Path where
  width : Nat
  extra : Nat
  next : Trace
  mark : Trace

def Path.span (t : Path) := t.width+2

def Path.good (t : Path) (w r : Nat) (p a : Trace) : Bool :=
  let u := part p r
  let z := Repeat.manyBits u w
  let ext := (past t.next (r+t.extra)).take t.extra
  t.next.length == 15 &&
    walk p w.testBit t.span == t.next &&
    Repeat.manyBits p w % 2^t.span == w % 2^t.span &&
    walk u z.testBit t.span == part t.next r &&
    ext ++ part t.next r == past t.next (r+t.extra) &&
    examine t.width z ((u++p).take 4) a (ext.reverse ++ t.mark)

variable {p q a b u : Trace} {w n l d k : Nat} {x : Tape}

theorem splice (hq : q.length=15) (h : trace (steps x d) n d=past q d)
    (e : u ++ part q d=past q (d%15+k))
    (t : Future (steps x d) n (u.reverse++b)) :
    trace (steps x (d+k)) n (d+k)=past q (d+k) ∧ Future (steps x (d+k)) n b := by
  have r : u.length=k := by
    have z := congrArg List.length e
    rw [List.length_append,part,List.length_drop,past_len hq,hq] at z
    omega
  unfold Future at t
  rw [List.length_append,List.length_reverse,r,←steps_add,
    ←Nat.add_assoc,steps_add x (d+k) b.length] at t
  have te : trace (steps (steps x (d+k)) b.length) n (b.length+k)=
      b.reverse ++ u := by
    rw [Nat.add_comm b.length k,t,List.reverse_append,List.reverse_reverse]
  rw [Profile.join,reverse_cancel] at te
  have z := List.append_inj te ((size _ _ _).trans List.length_reverse.symm)
  refine ⟨?_,z.1⟩
  have equal : passes (steps x (d+k)) k=steps x d := by rw [steps_add,reverse_cancel]
  have s := Profile.join (steps x (d+k)) n k d
  rw [Nat.add_comm k d,z.2,equal,h] at s
  rw [s,past_more,←e,past,List.append_assoc]

theorem Path.apply (t : Path) (hn : 2≤n) (e : t.good w (d%15) p a=true)
    (h : Ready x n p d a) (v : Window x n t.span w.testBit) :
    Ready x (n+t.span) t.next (d+t.extra) t.mark := by
  have pe (q : Trace) : part q (d%15)=part q d := by simp [part]
  simp only [good,Bool.and_eq_true,beq_iff_eq,pe] at e
  obtain ⟨⟨⟨⟨⟨hq,hs⟩,stable⟩,walked⟩,split⟩,ok⟩ := e
  have z := steady hs stable
  have y := z.window v h.train
  have r := z.advance h.length hq y walked h.train
  have g := examine_ok hn y (recent h.length h.incoming h.train) h.mark ok
  have a := splice hq r split g
  exact ⟨hq,z.sweep v h.incoming,a.1,a.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin

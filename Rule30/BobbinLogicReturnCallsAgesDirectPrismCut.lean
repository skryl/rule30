import Rule30.BobbinLogicReturnCallsAgesDirectPrismSuffix
import Rule30.BobbinLogicTailNoControl

/-! Inspect a returning control at an arbitrary point during a call.
It must avoid the multiplier suffix at every such cut. This holds
also for word equality relaxed by one ordinary sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
open Action (act below rep)
open Drift (Sends)
open Edge (Ends)
set_option Elab.async false

variable {m v n s t r u w x y : Tape} {p q : Digit} {a k : Nat}

theorem rotate (h : SendsTo (p::s) m (q::t) n) (e : Sends [p] n [q] x) :
    Sends (s++[p]) (send p m).ones (t++[q]) x := by
  have z := afterFirst h
  have c := z.2.every p
  rw [Sends,Action.extend,Action.below.append,z.1]
  rw [act,act,below,below,c]
  exact ⟨congrArg (fun i => t++[i]) (List.cons.inj e.1).1,e.2⟩

theorem one (h : SendsTo (p::s) m (q::t) n) :
    Sends [p] m [q] (send p m).ones :=
  ⟨congrArg (fun i => [i]) (List.cons.inj h.1).1,rfl⟩

theorem moved (h : SendsTo (p::s) m (q::t) (m++rep v a))
    (g : SendsTo (q::t) v (q::t) (rep v 5)) :
    Sends (s++[p]) (send p m).ones (t++[q]) ((send p m).ones++rep (send q v).ones a) ∧
    Sends (t++[q]) (send q v).ones (t++[q]) (rep (send q v).ones 5) :=
  ⟨rotate h ((one h).join (Scale.copies (one g) a)),
   rotate g (Scale.copies (one g) 5)⟩

theorem drop (h : Sends (s++r) x (t++u) y) (e : s.length=t.length) :
    Sends r (below x s) u y := by
  obtain ⟨b,c⟩ := h
  rw [Action.extend] at b
  have z := congrArg (List.drop t.length) b
  have k : (act x s).length=t.length := by rw [Action.length,e]
  rw [List.drop_left,←k,List.drop_left] at z
  rw [Action.below.append] at c
  exact ⟨z,c⟩

def Apart (x y : Tape) := ¬Ends x y ∧ ∀k, ¬Ends (rep y k) x

theorem cuts (h : SendsTo (p::(s++r)) m (q::(t++u)) (m++rep v a))
    (g : SendsTo (q::(t++u)) v (q::(t++u)) (rep v 5))
    (d : a≤3) (e : s.length=t.length) (z : (send q v).ones≠[])
    (l : (send q v).ones.length≤(send p m).ones.length) :
    Apart (below m (p::s)) (below v (q::t)) := by
  obtain ⟨f,j⟩ := moved h g
  rw [List.append_assoc,List.append_assoc] at f
  rw [List.append_assoc] at j
  rw [below,below]
  exact ⟨after f j d z (drop f e) (drop j rfl),
    fun _ => before f j d z l (drop f e) (drop j rfl)⟩

theorem shifted (h : SendsTo (p::s) m (q::t) (m++rep v a))
    (g : SendsTo (q::t) v (q::t) (rep v 5)) (d : a≤3) (z : (send q v).ones≠[]) :
    ¬Ends (send p m).ones (send q v).ones := by
  obtain ⟨f,j⟩ := moved h g
  exact separate f j d z

theorem live (h : SendsTo (p::s) m (q::t) (m++rep v a))
    (g : SendsTo (q::t) v (q::t) (rep v 5)) (z : ¬Same m []) :
    (send p m).ones≠[] := by
  intro e
  have b : below [] s=[] := by
    clear h
    induction s with
    | nil => rfl
    | cons i s ih => exact ih
  have k := (afterFirst h).2
  rw [e,b,Same,send.nil,send.append] at k
  have r : (send (send 0 m).write (rep v a)).write=(send 0 m).write := by
    rw [Action.translate,stable a (neutral g)]
    exact (show ∀i : Digit,i+0=i by decide) _
  have j := congrArg State.write k
  change 0=(send _ (rep v a)).write at j
  rw [r] at j
  apply z
  apply state j.symm
  rw [translate] at e
  have l := congrArg List.length e
  simp only [Normal.move,List.length_map,List.length_nil] at l
  exact List.eq_nil_of_length_eq_zero l

theorem standard (f : Sends (p::(s++r)) (units 5) (p::(s++r)) unitWord)
    (h : SendsTo (p::(s++r)) m (q::(t++u)) (m++rep [2] a))
    (g : Sends (q::(t++u)) [2] (q::(t++u)) (rep [2] 5)) (d : a≤3)
    (e : s.length=t.length) : Apart (below m (p::s)) (below [2] (q::t)) := by
  have ne := live h (exactPath g) (Tail.Pulse.Lock.needMiddle f g h.1)
  apply cuts h (exactPath g) d e
  · exact (show ∀i : Digit,(send i [2]).ones≠[] by decide) _
  rw [show ∀i : Digit,(send i [2]).ones.length=1 by decide]
  exact List.length_pos_iff.mpr ne

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism

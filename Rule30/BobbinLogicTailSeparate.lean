import Rule30.BobbinLogicTailPulse

/-! A size-free obstruction to sharing a pulse history. At any cut,
one growing unit cannot be the prefix or suffix of any number of
shrinking units. The proof uses arbitrary repetitions of the same
history and holds even when the actual applied program only needs one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse
open Action (rep below)
open Drift (Sends)
set_option Elab.async false

inductive EndOf : Tape → Tape → Prop where
  | front (v z) : EndOf v (v++z)
  | rear (v z) : EndOf v (z++v)

variable {a b u v s t z : Tape}

theorem EndOf.size (e : EndOf a b) : a.length ≤ b.length := by
  cases e <;> simp

theorem EndOf.raise (e : EndOf a b) (p : Digit) : EndOf (Normal.move p a) (Normal.move p b) := by
  cases e with
  | front => rw [Normal.move,Normal.move,List.map_append]; exact EndOf.front _ _
  | rear => rw [Normal.move,Normal.move,List.map_append]; exact EndOf.rear _ _

theorem EndOf.extend {i j : Nat} (e : EndOf v (rep u i)) (le : i≤j) :
    EndOf v (rep u j) := by
  generalize g : rep u i=t at e
  cases e with
  | front w =>
    rw [←Nat.add_sub_of_le le,rep.add,g,List.append_assoc]
    exact EndOf.front _ _
  | rear w =>
    rw [←Nat.sub_add_cancel le,rep.add,g,←List.append_assoc]
    exact EndOf.rear _ _

theorem inject {w : Tape} (e : Action.act w s=Action.act w t) : s=t := by
  rw [←Infer.unique w s,e,Infer.unique]

/-- Matching inputs are also needed at the right edge. Their cursors
there are forced by the common exit and the inverse action. -/
theorem EndOf.after (e : EndOf v u) (h : Sends s v s a) (g : Sends s u s b) :
    EndOf a b := by
  rw [←h.2,←g.2]
  cases e with
  | front =>
    rw [Action.below.product]
    exact EndOf.front _ _
  | rear w =>
    have r : Action.act w s=s := by
      apply inject (w:=v)
      rw [←Action.append,g.1,h.1]
    rw [Action.below.product,r]
    exact EndOf.rear _ _

theorem volume (u : Tape) (n : Nat) : (rep u n).length=n*u.length := by
  induction n with
  | zero => rw [rep,Nat.zero_mul];rfl
  | succ n ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem growth (r : Nat) : r<5^r := by
  induction r with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

theorem repeatBoth (d : Sends s (rep u 5) s u) (m : Sends s v s (rep v 5)) (r : Nat) :
    ∃h, Sends h (rep u (5^r)) h u ∧ Sends h v h (rep v (5^r)) := by
  induction r with
  | zero =>
    simp only [Nat.pow_zero,rep,List.append_nil]
    exact ⟨[],⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨h,q,w⟩ := ih
    have x : Sends s (rep (rep u 5) (5^n)) s (rep u (5^n)) := Scale.copies d _
    have y : Sends h (rep v 5) h (rep (rep v (5^n)) 5) := Scale.copies w _
    rw [←rep.mul,Nat.mul_comm 5,←Nat.pow_succ] at x
    rw [←rep.mul,←Nat.pow_succ] at y
    exact ⟨s++h,x.thenRun q,m.thenRun y⟩

theorem separate (d : Sends s (rep u 5) s u) (m : Sends s v s (rep v 5)) (ne : v≠[])
    (k : Nat) : ¬EndOf v (rep u k) := by
  intro e
  let r := k+u.length
  have j : v.length>0 := List.length_pos_iff.mpr ne
  have a := growth r
  obtain ⟨h,q,w⟩ := repeatBoth d m r
  have f := ((e.extend (show k≤5^r by unfold r at *;omega)).after w q).size
  rw [volume] at f
  have b := Nat.mul_le_mul_left (5^r) j
  rw [Nat.mul_one] at b
  unfold r at *
  omega

theorem remainder (h : Sends (s++t) a (s++t) b) : Sends t (below a s) t b := by
  obtain ⟨e,f⟩ := h
  rw [Action.extend] at e
  rw [Action.below.append] at f
  have z := congrArg (List.drop s.length) e
  rw [List.drop_left,← Action.length a s,List.drop_left] at z
  exact ⟨z,f⟩

theorem ends (d : Sends (s++t) (rep u 5) (s++t) u)
    (m : Sends (s++t) v (s++t) (rep v 5)) (ne : v≠[]) (k : Nat) :
    ¬EndOf (below v s) (below (rep (rep u 5) k) s) := by
  intro e
  have r := e.after (remainder m) (remainder (Scale.copies d k))
  have y : Sends (s++t) (rep v 5) (s++t) (rep (rep v 5) 5) := Scale.copies m 5
  have nz : rep v 5≠[] := by
    intro a
    have f : (rep v 5).length=0 := by rw [a];rfl
    rw [volume] at f
    have := List.length_pos_iff.mpr ne
    omega
  exact separate d y nz k r

theorem emittedEnds {p : Digit} (d : Sends (s++p::t) (rep u 5) (s++p::t) u)
    (m : Sends (s++p::t) v (s++p::t) (rep v 5)) (ne : v≠[]) (k : Nat) :
    ¬EndOf (profile (below v s)).ones (profile (below (rep (rep u 5) k) s)).ones := by
  intro e
  rw [show s++p::t=s++[p]++t by simp] at d m
  apply ends (s:=s++[p]) d m ne k
  rw [Action.below.append,Action.below.append,below,below,below,below,emitted,emitted]
  exact e.raise p

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse

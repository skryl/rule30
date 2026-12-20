import Rule30.BobbinLogicTailSeparate

/-! Empty controls force the divider and multiplier onto the same
phase histories, possibly rotated once. This gives both the graph
condition and a prefix and suffix obstruction with no mass limit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse
open Drift (Sends)
open Action (rep below)
open Ages.Fold (Same)
set_option Elab.async false

variable {u v a b s t m : Tape} {k : Nat} {p : Digit}

theorem emptyHistory (g : Action.act m s=t) (e : Same m []) : s=t := by
  rw [Normal.same e s,Action.none] at g
  exact g

/-- If the surviving bulk divides after the low digit is removed, it
also divides on the incoming history. Copies commute before the call. -/
theorem head (g : Sends a (rep u k) b []) (d : Sends b (rep u 5) b u) :
    Sends a (rep u 5) a u := by
  have z := g.join d
  rw [←rep.add,Nat.add_comm,rep.add] at z
  obtain ⟨e,f⟩ := z
  rw [Action.append] at e
  have j := inject (e.trans g.1.symm)
  rw [Action.below.product,j,g.2,List.append_nil] at f
  exact ⟨j,f⟩

/-- Rotate the divider to the multiplier's time origin. -/
def rotated (u : Tape) (p : Digit) := (send p (rep u 5)).ones

theorem rotate (d : Sends (p::s) (rep u 5) (p::s) u) :
    Sends (s++[p]) (rep (rotated u p) 5) (s++[p]) (rotated u p) := by
  obtain ⟨x,y⟩ := d
  rw [Action.act] at x
  have first : Sends [p] (rep u 5) [p] (rotated u p) :=
    ⟨congrArg (fun q => [q]) (List.cons.inj x).1,rfl⟩
  have rest : Sends s (rotated u p) s u := ⟨(List.cons.inj x).2,y⟩
  have m : Sends s (rep (rotated u p) 5) s (rep u 5) := Scale.copies rest 5
  exact m.thenRun first

def Compatible (x y : State) (s t : Tape) :=
  Divider s x ∧ Multiplier t y ∧ (s=t ∨ ∃p r, s=p::r ∧ t=r++[p])

theorem middle (d : Sends s (rep u 5) s u) (h : Sends t v t (rep v 5))
    (g : Action.act m s=t) (e : Same m []) (r : (profile u).write≠0)
    (q : (profile v).write=0) (n : s≠[]) :
    Compatible (profile u) (profile v) s t := by
  have f := emptyHistory g e
  exact ⟨divide r n d,multiply q (f ▸ n) h,Or.inl f⟩

theorem terminal (w : Sends (p::s) (rep u k) b []) (d : Sends b (rep u 5) b u)
    (h : Sends t v t (rep v 5)) (g : Action.act m t=s++[p]) (e : Same m [])
    (r : (profile u).write≠0) (q : (profile v).write=0) :
    Compatible (profile u) (profile v) (p::s) t := by
  have f := emptyHistory g e
  exact ⟨divide r (by simp) (head w d),multiply q (by rw [f];simp) h,Or.inr ⟨p,s,rfl,f⟩⟩

theorem middleDisjoint (d : Sends s (rep u 5) s u) (h : Sends t v t (rep v 5))
    (g : Action.act m s=t) (e : Same m []) (ne : v≠[]) (n : Nat) :
    ¬EndOf v (rep u n) := by
  rw [←emptyHistory g e] at h
  exact separate d h ne n

theorem terminalDisjoint (w : Sends (p::s) (rep u k) b []) (d : Sends b (rep u 5) b u)
    (h : Sends t v t (rep v 5)) (g : Action.act m t=s++[p]) (e : Same m [])
    (ne : v≠[]) (n : Nat) : ¬EndOf v (rep (rotated u p) n) := by
  rw [emptyHistory g e] at h
  exact separate (rotate (head w d)) h ne n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse

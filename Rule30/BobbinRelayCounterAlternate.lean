import Rule30.BobbinRelayCounterSource

/-!
Two inputs may agree up to a conditional instruction and take
opposite exits. When the alternate successor is unconditional,
substituting just the alternate carried bit in the original strip
selects the alternate path, including its release. The threshold
bits of the alternate input are never installed into that strip.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Place Edge Atom history chosen read beginAt shift)
open Two.Ray (Table Label State)
open HiddenTile.Holly
set_option Elab.async false

def unconditional {Q : Type} : Instr Q → Prop
  | .decX .. | .decY .. => False
  | _ => True

variable {m j x y : Nat} {p : Table m} {a : Place m} {s t : State m} {w : Path m}

theorem fixed (q : a.pc=t.pc) (u : unconditional (p t.pc)) (f : Edge m) (x y : Nat) :
    (Paths.lookup p a.pc f=true ∧ read p x y (Paths.flag a f.1)=true) ↔ f=chosen p t := by
  rcases f with ⟨d,r⟩
  rw [q]
  unfold Paths.lookup chosen
  cases h : p t.pc <;> cases d <;> simp [Paths.flag,Paths.read,h,unconditional] at *

theorem lastPC (p : Table m) (t : State m) :
    (chosen p t).2=(Two.step p t).pc := by
  exact (Paths.Realizes.after (s:=t) (r:=beginAt t.pc) (x:=t.x) (y:=t.y)
    (by simp [Paths.Realizes,beginAt]) p).1

def LastFree (p : Table m) (t : State m) (j : Nat) :=
  unconditional (p (iterateSource (Two.step p) t (j+1)).pc)

theorem alternate (p : Table m) (g : Paths.Realizes a s x y) (q : a.pc=t.pc)
    (same : history p s j=history p t j) (f : LastFree p t j)
    (l : w.length=j+2) :
    OK (read p x y) (before p t (j+1)).bit (build a w) ↔ w=history p t (j+2) := by
  induction j generalizing s t a w with
  | zero =>
    rcases w with _|⟨e,_|⟨u,w⟩⟩ <;> try simp at l
    subst w
    rw [build,OK]
    simp only [before,actual,iterateSource,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true,entry,q,history,List.cons.injEq,and_true]
    rw [← and_assoc,borrowed]
    by_cases h : e=chosen p t
    · subst e
      simp only [true_and]
      exact fixed (p:=p) (a:=shift a (chosen p t)) (t:=Two.step p t)
        (lastPC p t) f u x y
    simp [h]
  | succ j ih =>
    rcases w with _|⟨e,_|⟨u,_|⟨k,w⟩⟩⟩ <;> try simp at l
    rw [build,OK,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
      entry,←and_assoc (a:=Paths.lookup p a.pc e=true),g.valid,history,List.cons.injEq]
    rw [history,history,List.cons.injEq] at same
    rw [same.1]
    by_cases h : e=chosen p t
    · subst e
      simp only [true_and]
      have u' := g.after p
      rw [same.1] at u'
      exact ih (s:=Two.step p s) (t:=Two.step p t) (w:=u::k::w)
        u' (lastPC p t) same.2 f (by simp_all)
    simp [h]

theorem replacement (p : Table m) (s t : State m) (q : s.pc=t.pc)
    (same : history p s j=history p t j) (f : LastFree p t j) :
    eval (scan s.pc (readout p s) (proposals s.pc (j+1))) (ready (before p t (j+1)).bit)=
      won (actual p t (j+1)) := by
  have r : history p t (j+2) ∈ proposals s.pc (j+1) := by
    rw [q]
    exact Reach.Pool.member_history p t _
  have e (w : Path m) (h : w∈proposals s.pc (j+1)) :
      OK (readout p s) (before p t (j+1)).bit (trial s.pc w) ↔ w=history p t (j+2) :=
    alternate p (by simp [Paths.Realizes,beginAt]) q same f (Reach.Pool.sound h).1
  rw [unique _ _ _ _ r e,trial,selected]

end Rule30.ForwardLoom.Bobbin.Relay.Counter

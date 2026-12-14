import Rule30.MiniPulse

/-!
Seven digits determine the final control, while two inverse scans
prepare a raw target on the next digit. The third scan updates it.
-/
namespace Rule30.Diagonal.Packets.Mini
open Sections
open GrowingWord (one two three write last append put)

def charge (b d : Bool) (t : Tape) :=
  reverseKeys (warm b) (put (true,d) (load (streamIn t)))

def entry (b d : Bool) (t : Tape) := append (op b true) (charge b d t)

structure Live (u : Tape) (n : Nat) (x b d : Bool) (t : Tape) : Prop where
  active : Active u n
  tail : drop u n = updateTail x (entry b d t)

variable {u t : Tape} {n : Nat} {x b d : Bool}

theorem Live.head (h : Live u n x b d t) :
    drop u n = append (op b x) (charge b d t) := by
  rw [h.tail]
  cases x with
  | true => rfl
  | false =>
    funext j
    change lower (entry b d t) j = _
    rw [lower_three (u:=entry b d t) rfl]
    cases j <;> rfl

theorem Live.before (h : Live u n x b d t) :
    u n = (true,x) ∧ (u (n+1)).1 = b ∧ (u (n+7)).2 = (d ^^ b) := by
  have a := congrFun h.head 0
  have c := congrFun h.head 1
  have e := congrFun h.head ((op b x).length+0)
  rw [GrowingWord.beyond,op_size,drop,Nat.add_zero] at e
  rw [e]
  refine ⟨a,?_,?_⟩
  · rw [show u (n+1) = _ from c]
    cases b <;> rfl
  · cases b <;> cases d <;> rfl

theorem Live.armed (h : Live u n x b d t) :
    Active (powers u 3) (n+7) ∧
    classify (powers u 3 (n+6)) = finalKey (!(x && b)) ∧
    drop (powers u 2) (n+7) = put (true,d) (load (streamIn t)) := by
  have e : keys u (n+7-1) (3+2) =
      .complement :: .reflect :: finalKey (!(x && b)) :: warm b := by
    have f := past_keys h.head h.active.pos (by rw [op_size];decide) (3+2)
    rw [op_size] at f
    rw [f]
    obtain ⟨a,p⟩ := active_keys h.active
    let q := fun k => classify (powers u k (n-1))
    obtain ⟨c,hc⟩ := onto (q 4)
    obtain ⟨v,hv⟩ := onto (q 5)
    change (through (op b x) (q 5 :: q 4 :: keys u (n-1) 3)).2 = _
    rw [← hv,← hc,p]
    exact op_check b x a c v
  have g := activated (n:=n+7) (by omega) e
  have a := g.2
  rw [show 3=2+1 by decide,keys,List.cons.injEq] at a
  have right : drop u (n+7) = charge b d t := by
    funext i
    have f := congrFun h.head ((op b x).length+i)
    rw [drop,GrowingWord.beyond,op_size,← Nat.add_assoc] at f
    exact f
  exact ⟨g.1,by rw [show n+6=n+7-1 by omega];exact a.1, by
    rw [past_data _ _ _ (by omega),a.2,right]
    exact (invert _ _).2⟩

theorem Live.ready (h : Live u n x b d t) : powers u 2 (n+7) = (true,d) :=
  congrFun h.armed.2.2 0

theorem Live.update (h : Live u n x b d t) :
    Sent (powers u 3) (n+7) (raised x b d) (streamIn t) := by
  obtain ⟨a,k,p⟩ := h.armed
  refine ⟨a,load_iff.mpr ⟨?_,?_⟩⟩
  · have e := Sections.cut (powers u 2) (n+6)
    rw [show n+6+1=n+7 by omega,show turn (powers u 2) = powers u 3 by rfl,k,p] at e
    have f := congrFun e 0
    rw [drop,Nat.add_zero,enc,put] at f
    rw [f]
    cases x <;> cases b <;> cases d <;> rfl
  · rw [show powers u 3 = turn (powers u 2) by rfl,(inverse _).1]
    funext i
    have e := congrFun p (i+1)
    rw [drop,put,show n+7+(i+1)=n+7+1+i by omega] at e
    exact e

theorem Sent.here {q : Digit} (h : Sent u n q t) : u n = q := (load_iff.mp h.tail).1

theorem Live.exit (h : Live u n x b d t) :
    Active (powers u 8) (n+20) ∧
    drop (powers u 8) (n+20) = updateTail (result x b d) t := by
  have e := h.update.transfer
  rw [raised_bit] at e
  exact e

end Rule30.Diagonal.Packets.Mini

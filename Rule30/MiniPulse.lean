import Rule30.MiniBlocks

/-!
The five-pass relay works from all four input pairs. Changing its
low bit substitutes exactly that bit for the next operand.
-/
namespace Rule30.Diagonal.Packets.Mini
open Sections
open GrowingWord (one two three write last append put scan)

variable {u t : Tape} {n : Nat} {d : Digit}

theorem activated {k : Nat} {s : List Key} (pos : 0<n)
    (e : keys u (n-1) (k+2) = .complement :: .reflect :: s) :
    Active (powers u k) n ∧ keys u (n-1) k = s := by
  change (classify (turn (turn (powers u k)) (n-1)) ::
      classify (turn (powers u k) (n-1)) :: keys u (n-1) k) = _ at e
  rw [List.cons.injEq,List.cons.injEq] at e
  exact ⟨⟨pos,(show ∀ a : Digit, classify a = .reflect → a=zero by
    rintro ⟨a,b⟩;cases a <;> cases b <;> decide) _ e.2.1,
    (show ∀ a : Digit, classify a = .complement → a.1=true by
      rintro ⟨a,b⟩;cases a <;> cases b <;> decide) _ e.1⟩,e.2.2⟩

theorem transmit {k : Nat} {s : List Key} {w : List Digit} {l : Nat}
    (p : drop u n = append w t) (size : w.length=l) (pos : 0<n)
    (e : keys u (n+l-1) (k+2) = .complement :: .reflect :: s) :
    Active (powers u k) (n+l) ∧
    drop (powers u k) (n+l) = applyKeys s t := by
  have a := activated (n:=n+l) (by omega) e
  have tail : drop u (n+l) = t := by
    funext i
    have f := congrFun p (w.length+i)
    rw [drop,GrowingWord.beyond,size,← Nat.add_assoc] at f
    exact f
  exact ⟨a.1,by rw [past_data _ _ _ (by omega),a.2,tail]⟩

structure Sent (u : Tape) (n : Nat) (d : Digit) (t : Tape) : Prop where
  active : Active u n
  tail : drop u n = append (pulse d) t

def streamIn := reverseKeys (sendKeys true)

theorem send_action (x : Bool) (v : Tape) :
    applyKeys (sendKeys x) (streamIn v) = updateTail x v := by
  cases x with
  | true => exact (invert (sendKeys true) v).2
  | false =>
    have g := (invert (sendKeys true) v).2
    change GrowingWord.scan zero (applyKeys [.reflect,.reflect,.complement,.add] (streamIn v)) = v at g
    rw [← GrowingWord.start] at g
    have z := congrArg undo g
    rw [(inverse _).1] at z
    change enc .complement (applyKeys [.reflect,.reflect,.complement,.add] (streamIn v)) = _
    rw [z];rfl

theorem Sent.transfer (h : Sent u n d (streamIn t)) :
    Active (powers u 5) (n+13) ∧
    drop (powers u 5) (n+13) = updateTail d.2 t := by
  rw [← send_action]
  apply transmit h.tail (pulse_size _) h.active.pos
  have e := past_keys h.tail h.active.pos (by rw [pulse_size];decide) 7
  rw [pulse_size] at e
  rw [show 5+2=7 by decide,e]
  obtain ⟨b,p⟩ := active_keys h.active
  let q := fun k => classify (powers u k (n-1))
  obtain ⟨c,hc⟩ := onto (q 4)
  obtain ⟨v,hv⟩ := onto (q 5)
  obtain ⟨w,hw⟩ := onto (q 6)
  obtain ⟨z,hz⟩ := onto (q 7)
  change (through (pulse d) (q 7 :: q 6 :: q 5 :: q 4 :: keys u (n-1) 3)).2 = _
  rw [← hz,← hw,← hv,← hc,p]
  exact pulse_check d.1 d.2 b c v w z

def load (t : Tape) := append driver (dec (classify two) t)

theorem driver_output (d : Digit) (t : Tape) :
    enc (classify d) (load t) = append (write d driver) t := by
  change scan d (append driver _) = _
  rw [GrowingWord.split,driver_end,GrowingWord.scan,right]

theorem load_iff :
    drop u n = append (pulse d) t ↔
    u n = d ∧ drop (undo u) (n+1) = load t := by
  have cut := Sections.cut (undo u) n
  rw [(inverse _).2] at cut
  constructor
  · intro h
    have a : u n = d := congrFun h 0
    refine ⟨a,?_⟩
    have e : drop u (n+1) = append (write d driver) t := by
      funext i
      have f := congrFun h (1+i)
      rw [drop,← Nat.add_assoc] at f
      rw [Nat.add_comm 1 i] at f
      exact f
    rw [cut,a,← driver_output] at e
    exact (left _ _).symm.trans ((congrArg (dec (classify d)) e).trans (left _ _))
  rintro ⟨a,b⟩
  rw [a,b,driver_output] at cut
  funext i
  cases i with
  | zero => exact a
  | succ i =>
    rw [drop,show n+(i+1)=n+1+i by omega]
    exact congrFun cut i

theorem Sent.patch {r : Row} {s : Nat} (b : Blank r)
    (h : Sent (pairAt r (s+1)) n d t) (z : Digit) :
    Sent (Sweep.branch r (s+1) n z (s+1)) n z t := by
  have old := load_iff.mp h.tail
  constructor
  · apply h.active.prefix
    intro i hi
    rw [Sweep.changed b, Sweep.splice_before _ _ _ _ hi, ← b.advance]
  rw [load_iff,Sweep.written]
  refine ⟨rfl,?_⟩
  rw [← old.2,Sweep.changed b,b.advance,(inverse _).1]
  funext i
  rw [drop,drop,Sweep.splice_input,if_neg (by omega)]

end Rule30.Diagonal.Packets.Mini

import Rule30.PacketRouteTable

namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append write last one two three put)
variable {u t : Tape} {n : Nat} {d : Digit}

structure Linked (u : Tape) (n : Nat) (d : Digit) (t : Tape) : Prop where
  active : Active u n
  tail : drop u n = append (relay d) t

private theorem seven_keys (h : Linked u n d t) :
    keys u (n+12) 7 = .complement :: .reflect :: route d.2 := by
  have e := past_keys h.tail h.active.pos (by rw [relay_size];decide) 7
  rw [relay_size,show n+13-1=n+12 by omega] at e
  rw [e]
  obtain ⟨b,p⟩ := active_keys h.active
  let q := fun k => classify (powers u k (n-1))
  obtain ⟨c,hc⟩ := onto (q 4)
  obtain ⟨v,hv⟩ := onto (q 5)
  obtain ⟨w,hw⟩ := onto (q 6)
  obtain ⟨z,hz⟩ := onto (q 7)
  change (through (relay d) (q 7 :: q 6 :: q 5 :: q 4 :: keys u (n-1) 3)).2 = _
  rw [← hz,← hw,← hv,← hc,p]
  exact checkRelay d.1 d.2 b c v w z

theorem Linked.transfer (h : Linked u n d t) :
    Active (powers u 5) (n+13) ∧
    drop (powers u 5) (n+13) = applyKeys (route d.2) t := by
  have e := seven_keys h
  change (classify (turn (turn (powers u 5)) (n+12)) ::
      classify (turn (powers u 5) (n+12)) :: keys u (n+12) 5) = _ at e
  rw [List.cons.injEq,List.cons.injEq] at e
  constructor
  · constructor
    · omega
    · rw [show n+13-1=n+12 by omega]
      exact (show ∀ a : Digit, classify a = .reflect → a=zero by
        rintro ⟨a,b⟩;cases a <;> cases b <;> decide) _ e.2.1
    · rw [show n+13-1=n+12 by omega]
      exact (show ∀ a : Digit, classify a = .complement → a.1=true by
        rintro ⟨a,b⟩;cases a <;> cases b <;> decide) _ e.1
  have tail : drop u (n+13) = t := by
    funext i
    have a := congrFun h.tail (13+i)
    rw [drop,← Nat.add_assoc,← relay_size d,GrowingWord.beyond] at a
    rw [relay_size] at a
    exact a
  rw [past_data _ _ _ (by omega),show n+13-1=n+12 by omega,e.2.2,tail]

def feed := reverseKeys (route true)

theorem route_action (x : Bool) (v : Tape) :
    applyKeys (route x) (feed v) = updateTail x v := by
  cases x with
  | true => exact (invert (route true) v).2
  | false =>
    have g := (invert (route true) v).2
    change GrowingWord.scan zero (applyKeys [.reflect,.complement,.reflect,.complement] (feed v)) = v at g
    rw [← GrowingWord.start] at g
    have z := congrArg undo g
    rw [(inverse _).1] at z
    change enc .complement (applyKeys [.reflect,.complement,.reflect,.complement] (feed v)) = _
    rw [z];rfl

end Rule30.Diagonal.Packets

import Rule30.QueueDialSeesawOpen

/-! Read both polarities. Each active input can be toggled at the actual receiver, independently of the rest of the packet. -/
namespace Rule30.Penta.Dial.Seesaw
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed


def touch (x : Row) (d e : Bool) := Quint.change (Quint.change x d 0) e 3
def patch (a b d e : Bool) :=
  (if d then (exposed a b ^^^ (1 <<< 0)) else exposed a b)
    ^^^ (if e then (1 <<< 3) else 0)
def joined (a b d e : Bool) := join 1 18 gate.bits (patch a b d e)

theorem active (h : Contact x y a b) (d e : Bool) :
    Has (touch x d e) 0 (width a b) (patch a b d e) := by
  have f : Has (Quint.change x d 0) 0 (width a b)
      (if d then (exposed a b ^^^ (1 <<< 0)) else exposed a b) := by
    cases d
    · exact h.held
    exact Recurrent.changed h.held 0
  cases e
  · rw [patch,if_neg (by decide : false≠true),Nat.xor_zero];exact f
  exact Recurrent.changed f 3

theorem source (h : Contact x y a b) (d e : Bool) :
    Has (touch x d e) (-18) (18+width a b) (joined a b d e) ∧
    LeftEq (gate.turn (touch x d e)) (close.load y) := by
  have g : LeftEq (touch x d e) (gate.load (close.load y)) := by
    intro i l
    have m (x : Row) (z : Bool) (j : Int) (e : i≠j) :
        Quint.change x z j i=x i := by
      cases z
      · rfl
      exact if_neg e
    rw [touch,m _ _ _ (by omega),m _ _ _ (by omega)]
    exact h.later i l
  obtain ⟨u,t⟩ := readied secondSafe g
  have v : Has (touch x d e) (-18) 18 gate.bits := u
  exact ⟨v.append (m:=width a b) (b:=patch a b d e) (active h d e),t⟩

theorem bits (a b d e : Bool) :
    (evolve (joined a b d e) 8).testBit 10=((a ^^ d) && (b ^^ e)) ∧
    (evolve (joined a b d e) 7).testBit 12=(!((a ^^ d) && (b ^^ e))) := by
  decide +revert +kernel

theorem pulse (h : Contact x y a b) (d e : Bool) :
    run (touch x d e) 8 0=((a ^^ d) && (b ^^ e)) ∧
    run (touch x d e) 7 1=(!((a ^^ d) && (b ^^ e))) := by
  have w := large a b
  have z := (source h d e).1
  exact ⟨(z.after (m:=11) 8 (by omega) 10 (by decide)).symm.trans (bits a b d e).1,
    (z.after (m:=13) 7 (by omega) 12 (by decide)).symm.trans (bits a b d e).2⟩

end Rule30.Penta.Dial.Seesaw

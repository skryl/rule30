import Rule30.HiddenTileYewRead
import Rule30.Register

/-! A westbound read front launched over blank cells.
After six ordinary steps its first eight bits alternate between
two known words, even with the unknown high continuation. -/
namespace Rule30.HiddenTile.Yew
open Fir (view)
open Routing.Op (LeftEq)
open Elm (length payload)

def flow (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => Register.tick (flow w t) (false,false)

def wave (b : Bool) (t : Nat) : Nat :=
  if t%2=0 then (if b then 123 else 38) else (if b then 19 else 246)

variable {x : Row} {b : Bool} {w t : Nat}

private theorem control (g : LeftEq x blank) (t : Nat) :
    Commands.pair (Carrier.ray (view x (-1)) t) 0=(false,false) := by
  have a (i : Int) (l : i≤0) : Carrier.ray (view x (-1)) t i=false := by
    induction t generalizing i with
    | zero =>
      rw [Carrier.ray,run,view,g _ (by omega)]
      rfl
    | succ t ih =>
      rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
      rfl
  rw [Commands.pair,a _ (by omega),a _ (by omega)]

private theorem packet (g : LeftEq x blank) (h : Register.Loaded (view x (-1)) w) (t : Nat) :
    Register.Loaded (Carrier.ray (view x (-1)) t) (flow w t) := by
  induction t with
  | zero => simpa only [Carrier.ray,Int.natCast_zero,Int.sub_zero,run,flow] using h
  | succ t ih =>
    rw [Carrier.add,flow]
    exact ih.tick _ (control g t)

private theorem firstSix (g : Strip x 0 (length b) (payload b)) :
    flow (Center.Reverse.word x 0 8) 6=wave b 6 := by
  let v : Fin 256 := ⟨Center.Reverse.word x 0 8,Center.Reverse.short ..⟩
  have h : ∀i : Fin 4,v.val.testBit i.val=(payload b).testBit i.val := by
    intro i
    rw [show v.val=Center.Reverse.word x 0 8 by rfl,Center.word_bit _ _ (by omega)]
    exact g _ (by cases b <;> simp [length] <;> omega)
  cases b
  · exact (by decide +kernel : ∀u : Fin 256,
      (∀i : Fin 4,u.val.testBit i.val=(payload false).testBit i.val) →
      flow u.val 6=wave false 6) v h
  have e : v.val=7 := by
    have a : ∀i : Fin 8,v.val.testBit i.val=(payload true).testBit i.val := by
      intro i
      rw [show v.val=Center.Reverse.word x 0 8 by rfl,Center.word_bit _ _ i.isLt]
      exact g _ (by change _<16;omega)
    exact (by decide +kernel : ∀u : Fin 256,
      (∀i : Fin 8,u.val.testBit i.val=(payload true).testBit i.val) → u.val=7) v a
  change flow v.val 6=_
  rw [e]
  decide

theorem launched (h : LeftEq x blank) (g : Strip x 0 (length b) (payload b))
    (l : 6≤t) (i : Nat) (e : i<8) :
    run x t (↑i-↑t)=(wave b t).testBit i := by
  let w := Center.Reverse.word x 0 8
  have p : Register.Loaded (view x (-1)) w := by
    intro j lo
    rw [view,show (-1:Int)+(↑j+1)=0+↑j by omega]
    exact (Center.word_bit _ _ lo).symm
  have z : flow w t=wave b t := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
    induction u with
    | zero => exact firstSix g
    | succ u ih =>
      let t := 6+u
      change flow w (t+1)=wave b (t+1)
      rw [flow,ih (by omega)]
      by_cases e : t%2=0
      · rw [wave,wave,if_pos e,if_neg (show ¬(6+u+1)%2=0 by unfold t at e;omega)]
        cases b <;> decide
      rw [wave,wave,if_neg e,if_pos (show (6+u+1)%2=0 by unfold t at e;omega)]
      cases b <;> decide
  have d := packet h p t i e
  rwa [Carrier.ray,Fir.view_run,view,show (-1:Int)+(↑i+1-↑t)=↑i-↑t by omega,z] at d

end Rule30.HiddenTile.Yew

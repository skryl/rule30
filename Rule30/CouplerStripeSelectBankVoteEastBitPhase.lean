import Rule30.CouplerStripeSelectBankVoteEastBitFrames

/-! At a fixed return the input region through depth 17
is restored and the next raw bit has flipped. The following
cell can be tracked for both possible values of that bit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

abbrev State (x : Row) (b : Bool) := Shared (-17) x (row b)

theorem upper (b : Bool) : Cycle (row b) (-17) (span b) := by
  have z : Fast.Top (right (row b) (span b)) (-19) (reset b) :=
    frame b _ _ (by cases b <;> decide) (table b).2.2.2.1
  have g := z.higher 2
  have u := (load b).higher 2
  have e : reset b >>> 2=code b >>> 2 := by cases b <;> decide
  rw [e] at g
  intro i l
  rw [show i= -19+↑(2:Nat)+↑(i+17).toNat by omega,g,u]

theorem flipped (b : Bool) :
    right (row b) (span b) (-18)=true ∧ right (row b) (span b) (-19)=b := by
  have z : Fast.Top (right (row b) (span b)) (-19) (reset b) :=
    frame b _ _ (by cases b <;> decide) (table b).2.2.2.1
  exact ⟨(z 1).trans (by cases b <;> decide),(z 0).trans (by cases b <;> decide)⟩

theorem zero (b : Bool) :
    right (row b) (span b+(date+date)) (-19)=false ∧
    right (row b) (span b+span b) (-19)=false := by
  have q (t : Nat) : right (row b) t (-19)=Roll.atTime (code b) 54 t 0 := by
    unfold right
    exact Roll.read (load b) (by cases b <;> decide) (table b).1 t 0 (by decide)
  exact ⟨(q _).trans (table b).2.2.2.2.1,(q _).trans (table b).2.2.2.2.2⟩

variable {x y : Row} {b : Bool}

theorem bit18 (h : State x b) (t : Nat) :
    right x t (-18)=(right (row b) t (-18) ^^ x (-18)) := by
  have g := Switch.Register.flip (i:=-18) (x:=x) (y:=row b)
    (fun i l => h _ (by omega)) t
  rw [blank (seed b) _ (by decide),Bool.xor_false] at g
  exact (show ∀a b c : Bool,(a ^^ b)=c → a=(b ^^ c) by decide) _ _ _ g

theorem reference (h : State x b) (v : State y b) (e : x (-18)=y (-18)) :
    Shared (-18) x y := by
  intro i l
  by_cases u : i= -18
  · rw [u,e]
  exact (h i (by omega)).trans (v i (by omega)).symm

theorem mask (h : State x b) {s : Nat}
    (u : right (row b) s (-19)=b) (v : right (row b) (span b+s) (-19)=false) :
    right x s (-19)=(x (-19) ^^ b) := by
  cases w : x (-18) with
  | false =>
    have f := reference h (show State (row b) b from fun _ _ => rfl)
      (w.trans (blank (seed b) _ (by decide)).symm)
    have g := Switch.Register.flip (i:=-19) (x:=x) (y:=row b)
      (fun i l => f _ (by omega)) s
    rw [u,blank (seed b) _ (by decide),Bool.xor_false] at g
    exact (show ∀a b c : Bool,(a ^^ b)=c → a=(c ^^ b) by decide) _ _ _ g
  | true =>
    have f := reference h (show State (right (row b) (span b)) b from upper b)
      (w.trans (flipped b).1.symm)
    have g := Switch.Register.flip (i:=-19) (x:=x) (y:=right (row b) (span b))
      (fun i l => f _ (by omega)) s
    rw [←Switch.Register.add,v,Bool.xor_false,(flipped b).2] at g
    exact g

end Rule30.WriteChain.Select.Bank.Vote.East.Bit

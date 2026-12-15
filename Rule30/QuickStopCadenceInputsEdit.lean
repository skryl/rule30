import Rule30.QuickStopCadenceInputsResult
import Rule30.Locality

/-! A comparison run inverts just the literal site-30 read at
the odd contact. Three ticks later the full row can again be
represented by the standard western field and a packed eastern word. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word Cfg)

def Entire (x : Row) (z : Nat) := ∀ i : Nat,x (1+↑i)=z.testBit i

variable {x : Row} {z t : Nat}

theorem Entire.step (g : Entire x z) :
    Entire (Rule30.step x) (Watched.tick (x 0) z) := by
  intro i
  have p : Upper x (i+2) z := fun j _ => g j
  exact p.step i (by omega)

theorem Entire.change (g : Entire x z) :
    Entire (Triplet.flip x 30) (z ^^^ 2^29) := by
  intro i
  rw [Triplet.flip,Nat.testBit_xor,Nat.testBit_two_pow,g]
  by_cases v : i=29
  · subst i
    simp
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem Entire.path (g : Entire x z) (a : Primed x) (l : t≤11) :
    Entire (run x t) (forward z t) := by
  induction t with
  | zero => exact g
  | succ t ih =>
    have p := (ih (by omega)).step
    rw [a.clock (by omega)] at p
    exact p

def changed (x : Row) := Triplet.flip (run x 8) 30

theorem shielding (x : Row) (j : Int) (l : j+↑t<30) :
    run (changed x) t j=run x (8+t) j := by
  rw [run_add]
  apply light_cone
  intro i _ h
  rw [changed,Triplet.flip,if_neg (by omega)]

def push (z : Nat) : Nat → Nat
  | 0 => forward z 8 ^^^ 2^29
  | n+1 => Watched.tick ((0x7c3:Nat).testBit (8+n)) (push z n)

theorem restore (a : Primed (seedRow z)) :
    run (changed (seedRow z)) 3=seedRow (push z 3) := by
  have go (t : Nat) (l : t≤3) : Entire (run (changed (seedRow z)) t) (push z t) := by
    induction t with
    | zero =>
      have g : Entire (seedRow z) z := fun j => east _ (j+1) j (by omega)
      exact (g.path a (by decide : 8≤11)).change
    | succ t ih =>
      have h := (ih (by omega)).step
      rw [shielding _ _ (by omega),a.clock (by omega)] at h
      exact h
  funext i
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [shielding _ _ (by omega),show 8+3=11 by decide,
      (a.armed.reset a.wait).1,seedRow,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [go 3 (by decide),seedRow,Decade.east]

end Rule30.Quick.Stop.Free.Port.Cadence.Independent

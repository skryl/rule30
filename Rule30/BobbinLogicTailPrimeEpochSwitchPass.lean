import Rule30.BobbinLogicTailPrimeEpochSwitchUse

/-!
The low operand is restored after a full pass. The accumulated
result has gained one and its new parity is a literal gate input.
One step later the next high operand has been held or updated
arithmetically, with the choice controlled by this result and any
chosen lower cell.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Ruler.Tapped.Flow (Digital)
open Arithmetic (Agree)
open Transit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {f : Signals} {a m x y : Nat}

/-- Altering the high operand by an arbitrary amount preserves
    the complete lower trajectory and adds that amount at every step. -/
theorem offset (p : Digital f) (hx : x<2^m) (hy : 0<y) (j t : Nat) :
    let v := run f m (x,y) t
    run f m (x,y+j) t=(v.1,v.2+j) := by
  dsimp only
  rw [execute p hx (by omega : 0<y+j),execute p hx hy,setting_add f _ _ hy,
    Nat.add_right_comm _ _ t,cycle]
  rfl

/-- A raw flip corresponds exactly to a change of the full natural,
    including the direction where underflow must be excluded. -/
theorem changed (p : Digital f) (m n : Nat) :
    decide (amount f m (n+1)≠amount f m n)=(f n m ^^ f (n+1) m) := by
  have v : (instruction f m (phase m n)).act (amount f m n)=amount f m (n+1) :=
    congrArg Prod.snd (step_view p m n)
  rw [←changes p m n,←v]
  have w := safe f m n
  generalize instruction f m (phase m n)=op at w ⊢
  cases op <;> simp [Op.act,Op.changes] at w ⊢
  all_goals omega

def afterPass (f : Signals) (m : Nat) : Signals := fun n => f (n+2^m)

theorem after_digits (p : Digital f) (m : Nat) : Digital (afterPass f m) := by
  intro j n
  rw [afterPass,afterPass,Nat.add_right_comm,p]

/-- At the starting visit all the selected lower bits are the same
    except for the signed parity, which is about to be complemented. -/
theorem restore (p : Digital f) (lt : a<m) (u v : Bool) (aux : Arithmetic.Tape)
    (n : Nat) (e : Agree (m+1) (f (n+2^m)) (Lag.branch aux a m u v)) :
    Agree (m+1) (f n) (Lag.branch aux a m u (!v)) := by
  intro j l
  by_cases h : j=m
  · subst j
    have z := e m (by omega)
    simp only [p m n,Lag.branch,if_neg (Nat.ne_of_gt lt),if_pos rfl] at z ⊢
    exact (show ∀a b : Bool,(!a)=b → a=(!b) by decide) _ _ z
  have w := p.stable (by omega : j<m) n 1
  rw [Nat.mul_one] at w
  rw [←w,e j l]
  simp [Lag.branch,h]

/-- Choose the initial phase by a finite search. The same four
    phases work throughout arbitrarily many complete double passes. -/
theorem phases (p : Digital f) (lt : a<m) :
    ∃aux l r z,∀u v,∃x<2^(m+1),∀j,
      let n := x+2^(m+1)*j
      let k := n+2^m
      Agree (m+1) (f n) (Lag.branch aux a m u (!v)) ∧
      Agree (m+1) (f k) (Lag.branch aux a m u v) ∧
      (f k (m+1) ^^ f (k+1) (m+1))=(z ^^ ((u ^^ l) && (v ^^ r))) := by
  have g := after_digits p m
  obtain ⟨aux,l,r,z,selects⟩ := Lag.gate (Lag.lookup.odd g g (m+1)) lt (Nat.lt_succ_self _)
  refine ⟨aux,l,r,z,fun u v => ?_⟩
  obtain ⟨x,hx,e⟩ := Lag.assign g (m+1) (Lag.branch aux a m u v)
  refine ⟨x,hx,fun j => ⟨restore p lt u v aux _ (e j),e j,?_⟩⟩
  have w := Lag.lookup.low (afterPass f m) (afterPass f m) (m+1) _ _ (e j)
  rw [Lag.lookup.toggles g g,Capture.Relation.delta,selects,afterPass,afterPass,
    Nat.add_right_comm _ 1 (2^m)] at w
  exact w

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

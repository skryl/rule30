import Rule30.CouplerStripeSelectLatchFlight

/-! A two-tick common boundary protects every unused instruction. Read also supplies a literal marker, so a conventional addressed receiver can follow immediately. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def Wall (r : Op) (x : Row) (i : Int) :=
  ∀t,t<2 → Match (right x t) i (Gate.observe (base r) t) 2

theorem small (r : Op) : base r<2^10 := Nat.mod_lt _ (by decide)

theorem readyWall (y : Row) (i : Int) (r : Op) : Wall r (finalPad y i r) i := by
  have h : Match (finalPad y i r) i (base r) 10 := by
    intro k u
    rw [finalPad,Gate.high (j:=i) (Gate.blank i (small r)) (by omega) _ _ _ (by omega),
      Gate.cells i _ 10 k u]
  intro t u
  exact Gate.points h t (by omega)

variable {x y : Row} {i : Int} {n : Nat} {r : Op} {b p : Bool}

theorem shield (l : Lower x y i)
    (a : Wall r x i) (d : Wall r y i) (t : Nat) (e : t≤2) :
    Lower (right x t) (right y t) i := by
  induction t with
  | zero => rwa [Switch.Register.start,Switch.Register.start]
  | succ t ih =>
    have w (k : Int) (u : 0≤k) (v : k<i+2) : right x t k=right y t k := by
      by_cases h : k<i
      · exact ih (by omega) k u h
      rw [show k=i+↑(k-i).toNat by omega,
        a t (by omega) _ (by omega),d t (by omega) _ (by omega)]
    intro k u v
    rw [advance,advance,w k u (by omega),w _ (by omega) (by omega),
      w _ (by omega) (by omega)]

theorem delivery (h : Inlet x (build y i r n) (port i n) b p) (l : 0≤i) :
    Inlet (right x (delay n+2)) y i (addr r b p) (value r b p) ∧
    (r=.read → right x (delay n+2) (i+1)=true) := by
  obtain ⟨z,u⟩ := packet h l
  have a : Wall r (right x (delay n)) i := by
    intro t e
    rw [←same r b p z t e]
    exact Gate.points u t (by omega)
  rw [Switch.Register.add]
  refine ⟨⟨?_,after r (code b p z),?_,program r b p z⟩,?_⟩
  · intro k j v
    rw [shield (future h) a (readyWall _ _ _) 2 (by decide) k j v]
    exact Gate.low (j:=i) (Gate.blank i (small r)) (by omega) y 2 k j v
  · intro k j
    exact sound u 2 k (by omega)
  intro g
  subst r
  exact (sound u 2 1 (by decide)).trans (marker _ _ _)

end Rule30.WriteChain.Select.Latch

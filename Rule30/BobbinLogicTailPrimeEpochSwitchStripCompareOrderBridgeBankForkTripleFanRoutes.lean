import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanInteraction

/-! The distance from the verified register to
the actual receiver input leaves room for the whole catalog.
Every repeated action has one common zero-mask source. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)
open Rail (Contact)

def side (n : Nat) := decide ((destination n-87869)%2=1)

def distance (n : Nat) := (destination n-87869)/2

def fromTime (n t : Nat) := max (ready (n+1)) (max t settled+distance n)

theorem far (n : Nat) : 92121+n≤destination n := by
  induction n with
  | zero =>
    have h := laterRank 0
    unfold size at h
    exact h
  | succ n ih =>
    have g : destination n<destination (n+1) := growing (n+1)
    omega

theorem geometry (n : Nat) :
    destination n=emitter (side n) 0+2*distance n+2 ∧ 2126≤distance n := by
  have h := far n
  unfold emitter point side distance
  by_cases a : (destination n-87869)%2=1
  · simp only [decide_eq_true a,Bool.toNat_true]
    omega
  simp only [decide_eq_false a,Bool.toNat_false]
  omega

theorem active (n t : Nat) (l : ready (n+1)≤t) (a b z : Bool) :
    Active (Packed.encode a b z) t (destination n) (width (n+1)) := by
  have g := (pair (n+1)).right (4*phase a b z+t) (by omega)
  obtain ⟨w,y,h⟩ := g
  rw [same]
  constructor <;> simp only [←Carrier.add,←Nat.add_assoc,destination] <;> assumption

theorem controlAgain (n t : Nat) (l : ready (n+1)≤t) (a b z : Bool) (k : Nat) :
    control n (t+width (n+1)*k) a b z=control n t a b z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ((active n (t+width (n+1)*k) (by omega) a b z).lower _ (by omega)).trans ih

theorem emitterAgain (n u d : Nat) (l : settled≤u) (e : d<2127)
    (a b z : Bool) (k : Nat) :
    Trio.bit (Packed.encode a b z) (emitter (side n) d) (u+width (n+1)*k)=
    Trio.bit (Packed.encode a b z) (emitter (side n) d) u := by
  have j : emitter (side n) d≤87866+size := by
    unfold emitter point size
    cases side n <;> simp <;> omega
  rw [Trio.bit,Trio.bit,same,←Carrier.add,←Carrier.add,←Nat.add_assoc,period,
    Nat.mul_assoc]
  exact ((whole.later (show settled≤4*phase a b z+u by omega)).times (2^n*k)) _ (by omega)

def direct (n t e : Nat) (a b z w : Bool) :=
  let x := Packed.encode a b z
  Contact x (emitter (side n) e) (destination n) (t-distance n+e) (distance n-e)
    w (Trio.bit x (destination n) t) false

theorem route (n t : Nat) (l : fromTime n 0≤t) :
    ∃e : Nat,e<2127 ∧ ∀a b z : Bool,∀k : Nat,
      direct n (t+width (n+1)*k) e a b z (control n t a b z) := by
  unfold fromTime at l
  obtain ⟨y,h⟩ := geometry n
  obtain ⟨p,g⟩ := functions (side n) (t-distance n) (by omega) (control n t)
  let e := locate (side n) (t-distance n) (labels (control n t))
  have v : e<2127 := p
  refine ⟨e,p,?_⟩
  intro a b z k
  let u := t+width (n+1)*k
  have c : u-distance n+e+(distance n-e)=u := by unfold u;omega
  have q : destination n=emitter (side n) e+2*(distance n-e)+2 := by
    unfold emitter at y ⊢
    omega
  apply Packed.evidence q
  · rw [show t+width (n+1)*k-distance n+e=t-distance n+e+width (n+1)*k by omega,
      emitterAgain _ _ _ (by omega) v]
    exact g a b z
  · rw [c,Bool.xor_false]
    exact controlAgain n t (by omega) _ _ _ k
  · rw [c]
    exact (active n u (by unfold u;omega) a b z).zero
  rw [c]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave

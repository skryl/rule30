import Rule30.BobbinLogicTailPrimeEpochSwitchPass
import Rule30.BobbinLogicTailPrimeEpochSwitchWitness

/-!
A pass of the lower arithmetic table supplies a newly computed bit
to the next operation on the higher natural. All four raw input
cases recur, each on a fixed installation for each initial natural.
The two arithmetic interpretations share the same physical digits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
open Ruler.Tapped.Flow (Digital)
open Arithmetic (Agree)
open Transit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {d i m a x y : Nat} {R : Nat → Nat} {p : Chain.Signs}
variable {f : Split.Signals}

/-- At the end of a pass, the site m holds the signed parity of
    the new lower arithmetic result. The very next operation acts
    on the full higher natural. -/
def Receives (f trace : Split.Signals) (m a x y : Nat)
    (aux : Arithmetic.Tape) (u v change : Bool) :=
  let n := Split.setting f (m+1) x y
  let high := fun t => (Split.run f (m+1) (x,y) t).2
  let low := fun t => Split.amount f m (n+t)
  ∀j,let t := 2^(m+1)*j
     let k := t+2^m
     high t=y+j ∧
     Agree (m+1) (trace t) (Lag.branch aux a m u (!v)) ∧
     Agree (m+1) (trace k) (Lag.branch aux a m u v) ∧
     low k=low t+1 ∧ trace k m=((low t+1).testBit 0 ^^ f 0 m) ∧
     (trace k (m+1) ^^ trace (k+1) (m+1))=change ∧
     decide (high (k+1)≠high k)=change

private theorem receive (g : Digital f) (hx : x<2^(m+1)) (hy : 0<y)
    (aux : Arithmetic.Tape) (u v change : Bool) (trace : Split.Signals)
    (e : ∀t,trace t=f (Split.setting f (m+1) x y+t))
    (w : ∀j,let n := x+2^(m+1)*j
            let k := n+2^m
            Agree (m+1) (f n) (Lag.branch aux a m u (!v)) ∧
            Agree (m+1) (f k) (Lag.branch aux a m u v) ∧
            (f k (m+1) ^^ f (k+1) (m+1))=change) :
    Receives f trace m a x y aux u v change := by
  let n := Split.setting f (m+1) x y
  let q := y-(Split.bias f (m+1) x).toNat
  dsimp only [Receives]
  intro j
  let t := 2^(m+1)*j
  have z := w (q+j)
  dsimp only at z
  rw [Nat.mul_add,←Nat.add_assoc] at z
  have eq : Split.amount f m (n+t+2^m)=Split.amount f m (n+t)+1 := by
    have r := congrArg Prod.snd (Split.cycle f m (n+t) 1)
    simpa only [Split.view,Nat.mul_one] using r
  have parity := Split.visible g m (n+t+2^m)
  rw [eq] at parity
  have start : (Split.run f (m+1) (x,y) t).2=y+j := by
    have r := Split.gain g hx hy 0 j
    simpa only [Nat.zero_add,Split.run] using congrArg Prod.snd r
  refine ⟨start,?_,?_,?_,?_,?_,?_⟩
  · rw [e];exact z.1
  · rw [e,←Nat.add_assoc];exact z.2.1
  · rw [←Nat.add_assoc];exact eq
  · rw [e,←Nat.add_assoc]
    exact (show ∀a b c : Bool,a=(b ^^ c) → b=(a ^^ c) by decide) _ _ _ parity
  · rw [e,e,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact z.2.2
  rw [Split.execute g hx hy,Split.execute g hx hy]
  dsimp only [Split.view]
  rw [←Nat.add_assoc,←Nat.add_assoc,Split.changed g]
  exact z.2.2

def Passes (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) :=
  let f := physical seed R i p
  ∀a,a<m → ∃aux l r z,∀u v,∃x<2^(m+1),∀y,0<y →
    let n := Split.setting f (m+1) x y
    Receives f (taps R i p n) m a x y aux u v (z ^^ ((u ^^ l) && (v ^^ r)))

theorem passes (h : Tower seed d R) (i : Nat) (p : Chain.Signs) (m : Nat) :
    Passes R i p m := by
  dsimp only [Passes]
  intro a lt
  have g := physical_digits h i p
  obtain ⟨aux,l,r,z,w⟩ := Split.phases g lt
  refine ⟨aux,l,r,z,fun u v => ?_⟩
  obtain ⟨x,hx,q⟩ := w u v
  exact ⟨x,hx,fun y hy => receive g hx hy aux u v _ _ (sampled _ _ _ _) q⟩

/-- The same reversible code reads the high natural on every branch.
    The lower pass and the next update are on one Rule 30 orbit. -/
theorem received :
    ∃d R g,Tower seed d R ∧ Connected seed R g ∧
      ∀i m,Watched R i (g i) (m+1) ∧ Passes R i (g i) m := by
  obtain ⟨d,R,g,h,c,w⟩ := witnessed
  exact ⟨d,R,g,h,c,fun i m => ⟨w i _,passes h _ _ _⟩⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

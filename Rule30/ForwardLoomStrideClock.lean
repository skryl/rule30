import Rule30.ForwardLoomStrideLayout

/-! The physical template is exactly the board obtained by
putting the full raw input on a Queue with a calibrated stride. -/
namespace Rule30.SparseTag.Sync
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open Duel (raw)

private theorem scaled {f : Nat} (h : f%4=1) (j : Nat) (b : Bool) (w : Bits) :
    ∃ k, f*launch j (b::w)=launch j [b]+2^(j+2)*k := by
  let a := Rotor.Front.Pair.Compass.Queue.body (b::w)+1
  let z := Rotor.Front.Pair.Compass.Queue.body w
  have u : a=(Rotor.Front.Pair.Compass.Queue.body [b]+1)+4*(2*z) := by
    unfold a z
    rw [Rotor.Front.Pair.Compass.Queue.body,Rotor.Front.Pair.Compass.Queue.body,
        Rotor.Front.Pair.Compass.Queue.body]
    omega
  refine ⟨2*z+f/4*a,?_⟩
  rw [formula,formula,Nat.mul_left_comm,Nat.pow_add,Nat.mul_assoc,←Nat.mul_add]
  apply congrArg ((2^j)*·)
  change f*a=Rotor.Front.Pair.Compass.Queue.body [b]+1+4*(2*z+f/4*a)
  rw [Nat.mul_add 4 (2*z),←Nat.mul_assoc 4 (f/4),←Nat.add_assoc,←u,
      Nat.add_comm a,←Nat.succ_mul,show (4*(f/4)).succ=f by omega]

def origin (m n : Nat) (b : Bool) := factor m n b*launch 0 (raw m n b)
def canonical (m n : Nat) (b : Bool) := (plan m n).desk (origin m n b)
def clock (m n : Nat) (b : Bool) :=
  (canonical m n b).sped (factor m n b) (odd m n b) (launch 0 (raw m n b))

variable (m n : Nat) (b : Bool)

theorem placement : (plan m n).Aligned b (origin m n b) := by
  have s : (plan m n).age=factor m n b*(Duel.plan m n b).age := by
    rw [multiple]
    exact supplied m n
  unfold Layout.Aligned
  rw [s,origin,←Nat.mul_add,Duel.arrival]
  exact scaled (four m n b) _ b _

theorem active : start m n b=(clock m n b).x := by
  rw [installed,(plan m n).identical b (aligned m n b) (placement m n b) (enough m n)]
  have u : ∀ (p : CTS.Program) (s : Layout p) (e : Nat),s.start e=(s.desk e).x :=
    fun _ _ _ => rfl
  have v : ∀ (c : Clock) (f : Nat) (h : f%2=1) (e : Nat),(c.sped f h e).x=c.x :=
    fun _ _ _ _ => rfl
  rw [clock,v,canonical]
  exact u program (plan m n) (origin m n b)

theorem loaded : (clock m n b).Loaded program :=
  (canonical m n b).stillLoaded _ _ _ ((plan m n).loaded _)

theorem timing :
    (clock m n b).P*(Duel.plan m n b).age=ticks (Duel.size m n) := by
  change (seed program).P*factor m n b*(Duel.plan m n b).age=_
  rw [Nat.mul_assoc,multiple,ticks,supplied]

theorem position : (clock m n b).tap ((plan m n).address+1)+↑(ticks (Duel.size m n))=
    (plan m n).tap := by
  rw [clock,Clock.sameTap]
  exact (plan m n).position _

end Rule30.SparseTag.Sync

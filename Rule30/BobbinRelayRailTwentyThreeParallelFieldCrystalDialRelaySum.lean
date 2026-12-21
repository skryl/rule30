import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Arithmetic on two independent same-length operands. The decoder selects
only the raw sum positions and the last carry. All intermediate carries
are reused inside Rule 30.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.Trio.Logic

def value : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat + 2*value xs

def decode (y : Row) (c : Bool) (i : Nat) : Nat → Nat
  | 0 => c.toNat
  | m+1 => (read y i 6).toNat+2*decode y (read y i 8) (i+1) m

theorem pushed (c a b : Bool) (p : Items) :
    delivered c (p++[(a,b)])=carryBit a b (delivered c p) := by
  induction p generalizing c with
  | nil => rfl
  | cons w p ih =>
    obtain ⟨d,e⟩ := w
    exact ih _

theorem suffix (c : Bool) (p q : Items) :
    decode (board c (p++q)) (delivered c p) p.length q.length=
      (delivered c p).toNat+value (q.map Prod.fst)+value (q.map Prod.snd) := by
  induction q generalizing p with
  | nil => rfl
  | cons w q ih =>
    obtain ⟨a,b⟩ := w
    have r := ih (p++[(a,b)])
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil,pushed] at r
    obtain ⟨e,f⟩ := physical p q a b c
    rw [List.length_cons,decode,e,f,r,List.map_cons,List.map_cons,value,value]
    have t : ∀ x y z : Bool, (sum x y z).toNat+2*(carryBit x y z).toNat=
        x.toNat+y.toNat+z.toNat := by decide
    have := t a b (delivered c p)
    dsimp only
    omega

theorem addition (c : Bool) (u : Items) :
    decode (board c u) c 0 u.length=c.toNat+value (u.map Prod.fst)+value (u.map Prod.snd) :=
  suffix c [] u

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

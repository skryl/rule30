import Rule30.SuccinctTernaryPanel

/-!
The ordinary Rule 30 cells giving the three possible carry values and
the low digit of the current addition. Their positions and dates are
independent of every input and output. All observations use the same
infinite launch, and the next panel uses the generated carry marker.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem bitAt {i : Fin 5} {v : List Tile} {m p t : Nat} {b : Bool} {s : Stream}
    (a : Trio.Panel (pattern 2) (pattern i) (tape v) m p)
    (h : ∀j<36+m,source s j=SelectMap.seed v j)
    (e : (pattern i)[t]?.map Carry.bit=some b) :
    let T := 10+12*p+t
    Rule30.run (start s) T (↑T-↑(35+m:Nat))=b := by
  cases d : (pattern i)[t]? with
  | none => simp [d] at e
  | some r =>
    rw [d] at e
    have b := Option.some.inj (show some r.bit=some b from e)
    exact (raw a h d).trans b

theorem sum (s : Stream) (j : Nat) :
    Rule30.run (start s) (63061+122544*j) (-26126-50738*↑j)=answer s j := by
  have b : ∀n : Fin 6,(pattern (residue n.val))[3]?.map Carry.bit=
      some (decide (n.val%2=1)) := by decide +kernel
  have l : total (incoming s j) (s j)<6 := by
    unfold total
    have a := Bool.toNat_le (s j 0)
    have d := Bool.toNat_le (s j 1)
    have e := Bool.toNat_le (s j 2)
    omega
  have a := bitAt (addition s j) (s:=s) (b:=answer s j) (t:=3)
    (fun i h => early s j i (by omega)) (b ⟨_,l⟩)
  dsimp only at a
  rw [show 10+12*(10212*j+5254)+3=63061+122544*j by omega,
    show (↑(63061+122544*j:Nat):Int)-↑(35+(173282*j+89152):Nat)= -26126-50738*↑j by omega] at a
  exact a

theorem trit (s : Stream) (j : Nat) :
    let r := start s
    Rule30.run r (12+122544*j) (-23-50738*↑j)=decide (incoming s j=0) ∧
    Rule30.run r (13+122544*j) (-22-50738*↑j)=decide (incoming s j=2) ∧
    Rule30.run r (14+122544*j) (-21-50738*↑j)=decide (incoming s j=1) := by
  have h : ∀c : Fin 3,
      (pattern (state c))[2]?.map Carry.bit=some (decide (c=0)) ∧
      (pattern (state c))[3]?.map Carry.bit=some (decide (c=2)) ∧
      (pattern (state c))[4]?.map Carry.bit=some (decide (c=1)) := by decide +kernel
  obtain ⟨a,b,c⟩ := h (incoming s j)
  have x := bitAt (propagation s j) (full s j) a
  have y := bitAt (propagation s j) (full s j) b
  have z := bitAt (propagation s j) (full s j) c
  dsimp only at x y z
  rw [show 10+12*(10212*j)+2=12+122544*j by omega,
    show (↑(12+122544*j:Nat):Int)-↑(35+173282*j:Nat)= -23-50738*↑j by omega] at x
  rw [show 10+12*(10212*j)+3=13+122544*j by omega,
    show (↑(13+122544*j:Nat):Int)-↑(35+173282*j:Nat)= -22-50738*↑j by omega] at y
  rw [show 10+12*(10212*j)+4=14+122544*j by omega,
    show (↑(14+122544*j:Nat):Int)-↑(35+173282*j:Nat)= -21-50738*↑j by omega] at z
  exact ⟨x,y,z⟩

/-- Numerical value of the first n bits of a little-endian stream. -/
def amount (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => amount f n+2^n*(f n).toNat

def readSum (s : Stream) (j : Nat) :=
  Rule30.run (start s) (63061+122544*j) (-26126-50738*↑j)

theorem arithmetic (s : Stream) (n : Nat) :
    amount (readSum s) n+2^n*(incoming s n).val=
    amount (fun j => s j 0) n+amount (fun j => s j 1) n+amount (fun j => s j 2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := congrArg (fun x => 2^n*x) (transition (incoming s n) (s n)).2.2
    dsimp only [total] at a
    simp only [Nat.mul_add,←Nat.mul_assoc] at a
    rw [amount,amount,amount,amount,Nat.pow_succ,incoming,readSum,sum,answer]
    omega

end Rule30.Succinct.Ternary

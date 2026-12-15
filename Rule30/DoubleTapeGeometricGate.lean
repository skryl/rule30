import Rule30.DoubleTapeBranchSignal

/-! A twenty-cell intervention interface for signed arithmetic.
Only the low twenty bits are constrained. The six high bits in the
output cone can have any values. -/
set_option Elab.async false

namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def rawPair (u v : Bool) := u.toNat+2*v.toNat
def change (p hit : Bool) := if hit then (if p then 1 else 3) else 0
def preWord (p u v : Bool) :=
  912780+32*p.toNat+2*(u ^^ p).toNat+(!v).toNat

def gateWord (p u v hit : Bool) := preWord p u v ^^^ (hit.toNat <<< 18)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem rise (p u v : Bool) :
    let w := branchWord p false (!p) u v
    let a := evolve (w ||| (stockWord <<< 17)) 82
    let b := evolve (branchTrace w 59 ||| (stockWord <<< 17)) 9
    rawPair (a.testBit 1) (a.testBit 0)=rawPair u v ∧
    b &&& 131071=preWord p u v &&& 131071 := by
  cases p <;> cases u <;> cases v <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
private theorem gateResult (p u v hit : Bool) (a : Fin 64) :
    let z := evolve (gateWord p u v hit ||| (a.val <<< 20)) 12
    rawPair (z.testBit 1) (z.testBit 0)=(rawPair u v+change p hit)%4 := by
  cases p <;> cases u <;> cases v <;> cases hit <;> decide +revert +kernel

variable {x : Row} {p u v hit : Bool}
private theorem pairEq {a b c d : Bool} (e : a=b) (f : c=d) :
    rawPair a c=rawPair b d := by rw [e,f]


private theorem chunks {x : Row} {w : Nat} (h : Strip x 17 w) (k : Nat) :
    Strip (frame x (101*k)) 17 (branchTrace w k) := by
  induction k generalizing x w with
  | zero => rw [Nat.mul_zero,Ruler.origin,branchTrace];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,branchTrace]
    exact ih h.chunk

theorem Pair.prepare (h : Pair x p false (!p) u v) :
    second (frame x 82)=rawPair u v ∧ Fits (frame x 5968) 184 17 (preWord p u v) := by
  obtain ⟨a,b⟩ := rise p u v
  constructor
  · change rawPair (frame x 82 185) (frame x 82 184)=_
    exact (pairEq (Strip.slice (width:=17) h 82 1 (by decide) (by decide))
      (Strip.slice (width:=17) h 82 0 (by decide) (by decide))).trans a
  intro i hi
  have e := (chunks h 59).slice 9 i (by decide) hi
  rw [←add] at e
  have eq := congrArg (fun n => Nat.testBit n i) b
  dsimp only at eq
  rw [Nat.testBit_and,Nat.testBit_and,show 131071=Rule30.Plan.Packed.ones 17 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,Bool.and_true] at eq
  exact e.trans eq

private def six (x : Row) :=
  (x 204).toNat+2*(x 205).toNat+4*(x 206).toNat+
    8*(x 207).toNat+16*(x 208).toNat+32*(x 209).toNat

private theorem sixBits (x : Row) : six x<64 ∧
    ∀ i : Nat, i<6 → x (204+i)=(six x).testBit i := by
  have table (a b c d e f : Bool) :
      let z := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat
      z<64 ∧ a=z.testBit 0 ∧ b=z.testBit 1 ∧ c=z.testBit 2 ∧
        d=z.testBit 3 ∧ e=z.testBit 4 ∧ f=z.testBit 5 := by decide +revert +kernel
  obtain ⟨lt,a,b,c,d,e,f⟩ := table (x 204) (x 205) (x 206) (x 207) (x 208) (x 209)
  refine ⟨lt,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  exact f

theorem gateRead (h : Fits x 184 20 (gateWord p u v hit)) :
    second (frame x 12)=(rawPair u v+change p hit)%4 := by
  let w := gateWord p u v hit ||| (six x <<< 20)
  let y : Row := fun j => w.testBit (j-184).toNat
  have packed : Packed y 184 w := by
    intro i
    unfold y
    rw [show (184+(i:Int)-184).toNat=i by omega]
  obtain ⟨low,done⟩ := sixBits x
  have equal (j : Int) (lo : 184≤j) (hi : j<210) : x j=y j := by
    let i := (j-184).toNat
    change x j=w.testBit i
    rw [show w=gateWord p u v hit ||| (six x <<< 20) by rfl,
      Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<20
    · rw [decide_eq_false (by omega : ¬20≤i),Bool.false_and,Bool.or_false]
      have e := h i small
      rwa [show (184:Int)+i=j by unfold i;omega] at e
    have bound : gateWord p u v hit<2^20 := by
      cases p <;> cases u <;> cases v <;> cases hit <;> decide
    have big : gateWord p u v hit<2^i :=
      Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_true (by omega : 20≤i),Bool.true_and,Nat.testBit_lt_two_pow big,
      Bool.false_or]
    have e := done (i-20) (by unfold i;omega)
    rwa [show (204:Int)+↑(i-20:Nat)=j by unfold i;omega] at e
  have get (i : Nat) (hi : i<2) :
      frame x 12 (184+i)=(evolve w 12).testBit i :=
    (show frame x 12 (184+i)=frame y 12 (184+i) from
      light_cone (fun j lo hi => equal j (by omega) (by omega))).trans (packed.after _ _)
  exact (pairEq (get 1 (by decide)) (get 0 (by decide))).trans
    (gateResult p u v hit ⟨six x,low⟩)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

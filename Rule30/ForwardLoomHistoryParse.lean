import Rule30.ForwardLoomHistoryRecover

/-! At a Queue launch recover the program phase and tape from the
rank. The theorem assumes a launch, not just a strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open Fast (Clock)
open CTS (Program Config)

def unpack : Nat → Nat → Word
  | 0,_ => []
  | k+1,z => if z=0 then [] else decide (z%8=6)::unpack k (z/8)

theorem unpack_body (w : Word) (k : Nat) (a : body w≤k) : unpack k (body w)=w := by
  induction w generalizing k with
  | nil =>
    cases k <;> simp [unpack,body]
  | cons b w ih =>
    rw [body] at a ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [unpack,if_neg (by omega),
        show (4+2*b.toNat+8*body w)/8=body w by cases b <;> simp [Bool.toNat] <;> omega,
        ih _ (by omega)]
      cases b <;> simp [Bool.toNat] <;> omega

def launchRead (p : Program) (u : Nat) : Nat × Config p :=
  let r := u-1
  let j := Gray.index r
  let z := 2*(r/2^(j+1))
  (j/3,⟨phase p j,unpack z z⟩)

theorem launchRead_correct (p : Program) (j : Nat) (w : Word) :
    launchRead p (launch j w)=(j/3,⟨phase p j,w⟩) := by
  dsimp only [launchRead,launch]
  rw [Nat.add_sub_cancel,←selected,quotientAt,twice,unpack_body _ _ (Nat.le_refl _)]

theorem clockRead {p : Program} {s : Config p} {c : Clock} {n : Nat} (h : c.State s n) :
    (launchRead p (c.E+c.P*n/c.P)).2=s := by
  obtain ⟨j,a,e⟩ := h
  rw [Nat.mul_div_cancel_left _ c.positive,e,launchRead_correct,←a]

end Rule30.Rotor.Front.Pair.Compass.Queue

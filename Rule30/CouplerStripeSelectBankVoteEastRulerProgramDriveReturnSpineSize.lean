import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineWire

/-! Actual binary length with all word headers, zero counts
and origin. For n ranks starting at k the wire cost is
quadratic in n and linear in k for fixed n. The address
scanner's time is not covered by this size bound. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Succinct (Word)

def wire (k : Nat) (bs : List Bool) :=
  Succinct.number (-(seed k bs).start).toNat ++ (seed k bs).body.code

def unpack (w : List Bool) : Option Succinct.Seed := do
  let (n,left) := Succinct.readNumber w
  let body ← Word.decode left
  return ⟨-↑n,body⟩

theorem parse (k : Nat) (bs : List Bool) : unpack (wire k bs)=some (seed k bs) := by
  have e : (seed k bs).start≤0 := ((initialSeed k).built bs).nonpos
  simp only [wire,unpack,Succinct.number_ok,Word.roundtrip]
  rw [show -(↑(-(seed k bs).start).toNat:Int)=(seed k bs).start by omega]
  rfl

theorem extra (v : Succinct.Seed) (o : Int) (b : Bool) :
    (prepend v o b).body.code.length=v.body.code.length+21+2*(gap v o).log2 := by
  simp only [prepend,Word.zeros,Word.code,List.length_cons,List.length_nil,
    List.length_append,Succinct.number_length]
  rw [show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  omega

private theorem logarithm {u n : Nat} (h : u<2^n) : u.log2≤n := by
  by_cases e : u=0
  · rw [e];exact Nat.le_trans (Nat.log2_le_self _) (Nat.zero_le _)
  exact Nat.le_of_lt ((Nat.log2_lt e).mpr h)

variable {p : Frame} {k n : Nat} {v : Succinct.Seed}

theorem Aligned.distance (h : Aligned p v k) :
    (gap v (p.pos 0 64 k)).log2≤7+k := by
  apply logarithm
  have z := h.valid.near k
  have q := h.bound
  rw [Nat.pow_add,show (2:Nat)^7=128 by decide]
  unfold pulse at z
  unfold gap
  have f := h.ahead
  omega

theorem Aligned.cost (h : Aligned p v k) (bs : List Bool) (u : k+bs.length≤n) :
    (build p v k bs).body.code.length≤v.body.code.length+bs.length*(35+2*n) := by
  induction bs generalizing p v k with
  | nil => simp [build]
  | cons b bs ih =>
    have y := ih (h.advance b) (by simp at u;omega)
    rw [extra] at y
    have z := h.distance
    rw [build,List.length_cons,Nat.succ_mul]
    rw [List.length_cons] at u
    omega

theorem origin (k : Nat) (bs : List Bool) :
    (-(seed k bs).start).toNat<2^(8+(k+bs.length)) := by
  have a := (initialSeed k).built bs
  have z := a.valid.near (k+bs.length)
  have f := a.ahead
  have q := (written k bs).bound
  unfold tape at q
  rw [show root.left=0 by rfl] at q
  rw [Nat.pow_add,show (2:Nat)^8=256 by decide]
  unfold pulse at q z
  unfold seed
  have pos : 0<(2:Nat)^(k+bs.length) := Nat.pow_pos (by decide)
  omega

theorem quadratic (k : Nat) (bs : List Bool) :
    let n := bs.length
    (wire k bs).length≤25+2*(k+n)+n*(35+2*(k+n)) := by
  have l := logarithm (origin k bs)
  have q := (initialSeed k).cost bs (Nat.le_refl _)
  have r : first.body.code.length=6 := by
    simp only [first,Word.code,List.length_cons,List.length_nil,List.length_append,Succinct.number_length]
    rw [show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  rw [r] at q
  dsimp only
  rw [wire,List.length_append,Succinct.number_length]
  unfold seed at *
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine

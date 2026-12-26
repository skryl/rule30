import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCompact
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstProgram

/-! Binary initializer. Add each ten-bit block together
with its anchor and a binary repetition of zero. The
scanner consults only the partially loaded prefix. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Succinct (Word blank_read)
def blockWord (u : Literal) : Word := .lit (List.ofFn fun i : Fin 11 => localBit u i.val)
def prepend (v : Succinct.Seed) (o : Int) (u : Literal) : Succinct.Seed :=
  ⟨o-10,.join (blockWord u) (.join (.zeros (Spine.gap v o)) v.body)⟩

theorem size (u : Literal) : (blockWord u).width=11 := by simp [blockWord,Word.width]

theorem literalBit (u : Literal) {j : Nat} (l : j<11) :
    (blockWord u).bit j=localBit u j := by
  rw [Word.in_range _ j (by rwa [size])]
  simp only [blockWord,Word.expand,List.getElem_ofFn]

theorem decode (v : Succinct.Seed) (o : Int) (h : o<v.start) (u : Literal) :
    Spine.decode (prepend v o u)=piece (Spine.decode v) o u := by
  funext i
  by_cases a : i<o-10
  · rw [piece,if_neg (by omega),if_pos a,Spine.decode,Succinct.Seed.row,
      if_pos (show i<(prepend v o u).start from a),blank_read]
  rw [Spine.atSite _ (show (prepend v o u).start≤i from Int.le_of_not_gt a),piece]
  by_cases l : o<i
  · rw [if_pos l]
    simp only [prepend,Word.bit,Word.lookup,size,Word.width,Word.zeros,
      List.length_cons,List.length_nil,Spine.gap,if_neg (show ¬(i-(o-10)).toNat<11 by omega)]
    by_cases e : i<v.start
    · rw [if_pos (by omega),Nat.mod_one,Spine.decode,Succinct.Seed.row,if_pos e,blank_read]
      split <;> rfl
    rw [if_neg (by omega),Spine.atSite v (by omega),
      show (i-(o-10)).toNat-11-(v.start-o-1).toNat*(0+1)=(i-v.start).toNat by omega]
    rfl
  rw [if_neg l,if_neg a,←literalBit u (by omega)]
  simp only [prepend,Word.bit,Word.lookup,size,if_pos (show (i-(o-10)).toNat<11 by omega)]

def build (r : Spine.Frame) (v : Succinct.Seed) (k : Nat) : List Literal → Succinct.Seed
  | [] => v
  | u::us => build (put r k u) (prepend v (pos r k) u) (k+139) us

def seed (d : Input) (us : List Literal) := build (root d) (panelWord d) 141 us

def wire (d : Input) (us : List Literal) :=
  Succinct.number (-(seed d us).start).toNat ++ (seed d us).body.code

structure Aligned (r : Spine.Frame) (v : Succinct.Seed) (k : Nat) : Prop where
  ready : Ready r k
  row : Spine.decode v=r.row
  start : v.start=r.left
  nonpos : v.start≤0

variable {r : Spine.Frame} {v : Succinct.Seed} {k : Nat}

theorem base (d : Input) : Aligned (root d) (panelWord d) 141 :=
  ⟨ready d,panelExact d,rfl,by change (-39:Int)≤0;decide⟩

theorem Aligned.add (h : Aligned r v k) (u : Literal) :
    Aligned (put r k u) (prepend v (pos r k) u) (k+139) := by
  have a := h.ready.gap
  have b := h.start
  have c := h.nonpos
  refine ⟨(h.ready.advance u).1,?_,rfl,by change pos r k-10≤0;omega⟩
  rw [decode _ _ (by omega),h.row]
  rfl

theorem Aligned.loaded (h : Aligned r v k) (us : List Literal) :
    Aligned (load r k us) (build r v k us) (k+139*us.length) := by
  induction us generalizing r v k with
  | nil => exact h
  | cons u us ih =>
    rw [load,build,show k+139*(u::us).length=k+139+139*us.length by
      rw [List.length_cons,Nat.mul_succ];omega]
    exact ih (h.add u)

theorem compact (d : Input) (us : List Literal) :
    Spine.decode (seed d us)=(board d us).row := ((base d).loaded us).row

theorem parsed (d : Input) (us : List Literal) :
    Spine.unpack (wire d us)=some (seed d us) := by
  have e : (seed d us).start≤0 := ((base d).loaded us).nonpos
  simp only [wire,Spine.unpack,Succinct.number_ok,Succinct.Word.roundtrip]
  rw [show -(↑(-(seed d us).start).toNat:Int)=(seed d us).start by omega]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst

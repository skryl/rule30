import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSize
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchLong

/-! The full two-stage selector with arbitrary deep operands
uses forty initial bits and a succession of literal pins
separated by binary zero counts. The bound counts the
actual bit string, including the initial coordinate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def panelWord (d : Input) : Succinct.Seed :=
  ⟨-39,.lit (List.ofFn fun i : Fin 40 => (root d).row (-39+↑i.val))⟩

def pack (d : Input) (bs : List Bool) := Spine.build (root d) (panelWord d) 13 bs

def wire (d : Input) (bs : List Bool) :=
  Succinct.number (-(pack d bs).start).toNat ++ (pack d bs).body.code

theorem panelExact (d : Input) : Spine.decode (panelWord d)=(root d).row := by
  funext i
  by_cases l : i< -39
  · rw [Spine.decode,Succinct.Seed.row,if_pos (show i<(panelWord d).start from l),
      Succinct.blank_read,(valid d).left.2 _ l]
  rw [Spine.atSite _ (show (panelWord d).start≤i from Int.le_of_not_gt l)]
  have w : (panelWord d).body.width=40 := by simp [panelWord,Succinct.Word.width]
  by_cases g : 0<i
  · rw [Succinct.Word.outside _ _ (by rw [w];change 40≤(i- -39).toNat;omega),
      (valid d).east _ (by omega)]
  rw [Succinct.Word.in_range _ _ (by rw [w];change (i- -39).toNat<40;omega)]
  simp only [panelWord,Succinct.Word.expand,List.getElem_ofFn]
  congr 1
  omega

theorem aligned (d : Input) : Spine.Aligned (root d) (panelWord d) 13 :=
  ⟨valid d,panelExact d,fresh d,Int.le_refl _,by change (-39:Int)≤0; decide⟩

theorem compact (d : Input) (bs : List Bool) :
    Spine.decode (pack d bs)=(loadedRow d bs).row :=
  ((aligned d).built bs).identical

theorem reconstruct (d : Input) (bs : List Bool) :
    Spine.unpack (wire d bs)=some (pack d bs) := by
  have e : (pack d bs).start≤0 := ((aligned d).built bs).nonpos
  simp only [wire,Spine.unpack,Succinct.number_ok,Succinct.Word.roundtrip]
  rw [show -(↑(-(pack d bs).start).toNat:Int)=(pack d bs).start by omega]
  rfl

theorem wireCost (d : Input) (bs : List Bool) :
    let n := bs.length
    (wire d bs).length≤100+2*n+n*(61+2*n) := by
  have a := (aligned d).built bs
  have z := a.valid.near (13+bs.length)
  have f := a.ahead
  have q := (installAll d bs).bound
  unfold loadedRow at q
  rw [show (root d).left= -39 by rfl] at q
  have u : (-(pack d bs).start).toNat<2^(21+bs.length) := by
    rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide]
    unfold pulse at q z
    rw [Nat.pow_add,show (2:Nat)^13=8192 by decide] at q z
    unfold pack
    have positive : 0<(2:Nat)^bs.length := Nat.pow_pos (by decide)
    omega
  have l : (-(pack d bs).start).toNat.log2≤21+bs.length := by
    by_cases t : (-(pack d bs).start).toNat=0
    · rw [t];exact Nat.le_trans (Nat.log2_le_self _) (Nat.zero_le _)
    exact Nat.le_of_lt ((Nat.log2_lt t).mpr u)
  have w := (aligned d).cost bs (Nat.le_refl _)
  have e : (panelWord d).body.code.length=55 := by
    simp only [panelWord,Succinct.Word.code,List.length_cons,List.length_append,
      Succinct.number_length,List.length_ofFn]
    have u : (40:Nat).log2<6 := (Nat.log2_lt (by decide)).mpr (by decide)
    have w : ¬(40:Nat).log2<5 := fun h => (show ¬40<2^5 by decide) ((Nat.log2_lt (by decide)).mp h)
    omega
  rw [e,show 35+2*(13+bs.length)=61+2*bs.length by omega] at w
  dsimp only
  rw [wire,List.length_append,Succinct.number_length]
  unfold pack at *
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector

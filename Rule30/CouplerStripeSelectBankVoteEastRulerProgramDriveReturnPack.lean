import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnTwin
import Rule30.SuccinctSeed

/-! Succinct loading of a reference marker and its western
neighbor. The coordinate is an input to this loader. There is
no bound here on the cost of finding it from the rank. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Succinct (Word)

def literalRow (x : Row) (j : Nat) : Word :=
  .lit (List.ofFn fun i : Fin (j+1) => x i.val)

def pairSeed (x : Row) (j : Nat) (o : Int) (b d : Bool) : Succinct.Seed :=
  ⟨o-1,.join (.lit [d,b]) (.join (.zeros (-1-o).toNat) (literalRow x j))⟩

def unpack (x : Row) (j : Nat) (o : Int) (b d : Bool) :=
  (pairSeed x j o b d).row Succinct.blank Succinct.blank

theorem span (x : Row) (j : Nat) (o : Int) (b d : Bool) :
    (pairSeed x j o b d).body.width=2+((-1-o).toNat+(j+1)) := by
  simp [pairSeed,Word.width,Word.zeros,literalRow]

variable {x : Row} {j : Nat} {o : Int}

theorem literalAt (h : Seed x j) {i : Int} (e : 0≤i) :
    (literalRow x j).bit i.toNat=x i := by
  rw [literalRow,Word.bit,Word.lookup]
  by_cases k : i.toNat<j+1
  · rw [List.getElem?_eq_getElem (by simp;omega),List.getElem_ofFn]
    simp only [Option.getD_some,Int.toNat_of_nonneg e]
  rw [List.getElem?_eq_none (by simp;omega),h.east _ (by omega)]
  rfl

theorem view (h : Seed x j) (l : o<0) (b d : Bool) (i : Int) :
    unpack x j o b d i=if i=o-1 then d else if i=o then b else x i := by
  by_cases u : i<o-1
  · rw [unpack,Succinct.Seed.row,if_pos (by unfold pairSeed;dsimp;omega),
      Succinct.blank_read,if_neg (by omega),if_neg (by omega),East.blank h _ (by omega)]
  have f : unpack x j o b d i=(pairSeed x j o b d).body.bit (i-(o-1)).toNat := by
    have p := (pairSeed x j o b d).tail Succinct.blank (i-(o-1)).toNat
    rw [show (pairSeed x j o b d).start+↑(i-(o-1)).toNat=i by
      unfold pairSeed;dsimp;omega] at p
    exact p
  rw [f]
  by_cases v : i=o-1
  · rw [if_pos v,show (i-(o-1)).toNat=0 by omega]
    rfl
  rw [if_neg v]
  by_cases z : i=o
  · rw [if_pos z,show (i-(o-1)).toNat=1 by omega]
    rfl
  rw [if_neg z]
  simp only [pairSeed,Word.bit,Word.lookup,Word.width,Word.zeros,List.length_cons,
    List.length_nil,Nat.mul_one,if_neg (show ¬(i-(o-1)).toNat<2 by omega)]
  by_cases k : i<0
  · rw [if_pos (by omega),Nat.mod_one,East.blank h _ k]
    split <;> rfl
  rw [if_neg (by omega),show (i-(o-1)).toNat-(0+1+1)-(-1-o).toNat*(0+1)=i.toNat by omega]
  exact literalAt h (by omega)

theorem packed (h : Seed x j) {s : Nat} {q : Nat → Bridge.Point}
    (a : Ranks x s q) (k : Nat) (b d : Bool) :
    let u := if b then edit x q k else x
    unpack x j (Bridge.marker (q k)) b d=if d then second u q k else u := by
  have z := a.deep h k
  dsimp only
  funext i
  rw [view h (by omega)]
  by_cases e : i=Bridge.marker (q k)-1
  · cases b <;> cases d <;>
      simp [second,edit,Flow.change,e,East.blank h (Bridge.marker (q k)-1) (by omega),
        show Bridge.marker (q k)-1≠Bridge.marker (q k) by omega]
  by_cases f : i=Bridge.marker (q k)
  · cases b <;> cases d <;>
      simp [second,edit,Flow.change,f,East.blank h (Bridge.marker (q k)) (by omega),
        show Bridge.marker (q k)≠Bridge.marker (q k)-1 by omega]
  cases b <;> cases d <;> simp [second,edit,Flow.change,e,f]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return

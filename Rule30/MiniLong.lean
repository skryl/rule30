import Rule30.MiniLoad

/-!
A comparison on the baseline supply. At tick 9 the right-moving
coordinate -25696 first departs from the uncut periodic stock.
Reverting just that change determines a 41-bit interval at tick
17948. The long calculation uses packed Rule 30 in the Lean kernel.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Packet Plan.Packed
open Ground (right)

theorem after {x : Row} {j : Int} {n m a : Nat} (h : Has x j n a)
    (t : Nat) (fits : m+2*t≤n) : Has (right x t) j m (evolve a t) := by
  intro i hi
  rw [h.after t fits i hi,Ground.right]
  congr 1;omega

def segment := total >>> 22969

theorem tail_block : Has setup (-48705) 48718 total := by
  have a : Has setup (-48705) 23020 doubled := by
    intro i hi
    rw [stock_pair _ hi,agrees _ (by omega)]
  have b : Has setup (-48705+↑(23020:Nat)) 25698 patch := by
    intro i _
    rw [setup,if_neg (by omega),
      show (-48705+↑(23020:Nat)+(i:Int)+25685).toNat=i by omega]
  exact a.append b

theorem block : Has base (-25736) 36040 segment := by
  rw [witness]
  intro i hi
  rw [segment,Nat.testBit_shiftRight]
  by_cases h : 22969+i<48718
  · rw [tail_block _ h]
    congr 1;omega
  rw [setup_blank _ (by omega)]
  have e : total >>> 48718 = 0 := by decide +kernel
  have a := congrArg (fun z : Nat => z.testBit (i-25749)) e
  dsimp only at a
  rw [Nat.testBit_shiftRight,Nat.zero_testBit,
      show 48718+(i-25749)=22969+i by omega] at a
  exact a

private theorem firstCheck : ∀ t : Fin 10,
    (evolve segment t).testBit 40 =
      (if t.val=9 then false else stock (-25696+9045*t.val)) ∧
      (t.val=9 → stock (-25696+9045*t.val) = true) := by
  decide +kernel

theorem first (t : Nat) (ht : t≤9) :
    right base t (-25696) = (if t=9 then false else right stock t (-25696)) ∧
      (t=9 → right stock t (-25696)=true) := by
  have e : (evolve segment t).testBit 40 = right base t (-25696) :=
    after block t (m:=41) (by omega) 40 (by decide)
  rw [← e,rotated]
  exact firstCheck ⟨t,by omega⟩

private theorem earlierCheck : ∀ t : Fin 28,
    (evolve segment t).testBit 0 = stock (-25736+9045*t.val) := by
  decide +kernel

theorem earlier (t : Nat) (ht : t<28) :
    right base t (-25736) = right stock t (-25736) := by
  have e : (evolve segment t).testBit 0 = right base t (-25736) :=
    after block t (m:=1) (by omega) 0 (by decide)
  rw [← e,rotated]
  exact earlierCheck ⟨t,ht⟩

def restore (x : Row) := Forward.put (right x 9) (-25696) true

def struck := evolve segment 9 ^^^ (1 <<< 40)

private theorem struck_block : Has (restore base) (-25736) 36000 struck := by
  intro i hi
  have a := after block 9 (m:=36000) (by decide) i hi
  rw [struck,Nat.testBit_xor,a,Nat.one_shiftLeft,Nat.testBit_two_pow,restore,Forward.put]
  by_cases eq : i=40
  · subst i
    have f : right base 9 (-25696) = false := (first 9 (by decide)).1
    rw [show (-25736:Int)+↑(40:Nat)= -25696 by decide,f,if_pos rfl]
    rfl
  rw [if_neg (by omega)]
  simp [eq,Ne.symm eq]

def resultBits : Nat := 0x1ffe74d66fb

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem long_check : agree 41 (evolve struck 17939) resultBits = true := by
  decide +kernel

theorem long : Has (right (restore base) 17939) (-25736) 41 resultBits :=
  (after struck_block 17939 (m:=41) (by decide)).replace (Nat.le_refl _) long_check

end Rule30.Diagonal.Packets.Mini.Contact

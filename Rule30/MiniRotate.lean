import Rule30.MiniSeal

/-!
All time phases of the stock are translates of one another. A
bit-parallel check on the spatial period locates a synchronizing
word within every 131 sites of every phase.
-/
namespace Rule30.Diagonal.Packets.Mini
open Ground (right Sync)
open Packet Plan.Packed

theorem stock_pair : Has stock (-48705) 23020 doubled := by
  have b : Has stock (-48705+↑(11510:Nat)) 11510 tile := by
    intro i hi
    rw [stock,show ((-48705+↑(11510:Nat)+(i:Int)+48705)%11510).toNat=i by omega]
  exact stock_packed.append b

private theorem rotation_check :
    agree 11510 (evolve doubled 1) (doubled >>> 9045) = true := by decide +kernel

theorem rotation (i : Int) : right stock 1 i = stock (i+9045) := by
  let j := ((i+48705)%11510).toNat
  have a := ((stock_pair.after 1 (m:=11510) (by decide)).replace
    (Nat.le_refl _) rotation_check) j (by unfold j;omega)
  rw [Nat.testBit_shiftRight,stock_pair _ (by unfold j;omega),
      show (-48705:Int)+↑(9045+j:Nat) = -48705+j+9045 by omega,
      show (-48705:Int)+↑(1:Nat)+j = -48705+j+↑(1:Nat) by omega] at a
  rw [periodic _ i (-48705+j) (by unfold j;omega),
      shifted (i:=i+9045) (j:=-48705+j+9045) (by unfold j;omega)]
  exact a.symm

theorem rotated (t : Nat) (i : Int) : right stock t i = stock (i+9045*t) := by
  induction t generalizing i with
  | zero => simp [right,run]
  | succ t ih =>
    have e := rotation (i+9045*t)
    rw [Ground.step] at e
    simp only [right,run,Int.natCast_zero,Int.add_zero] at e
    rw [Ground.step,ih,ih,ih,show i+1+9045*t=i+9045*t+1 by omega,
      show i+2+9045*t=i+9045*t+2 by omega,e]
    congr 1;omega

private def pattern (x : Nat) :=
  (x >>> 2) &&& ((x ||| (x >>> 1) ||| (x >>> 3)) ^^^ ones 23020)

private def span (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => let v := span x k; v ||| (v >>> 2^k)

private theorem span_hit {x i k : Nat} (h : (span x k).testBit i = true) :
    ∃ d : Nat, d<2^k ∧ x.testBit (i+d)=true := by
  induction k generalizing i with
  | zero => exact ⟨0,by decide,h⟩
  | succ k ih =>
    rw [span,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rw [Nat.pow_succ]
    rcases h with a|a
    · obtain ⟨d,l,e⟩ := ih a
      exact ⟨d,by omega,e⟩
    obtain ⟨d,l,e⟩ := ih a
    exact ⟨2^k+d,by omega,by rwa [show i+(2^k+d)=2^k+i+d by omega]⟩

private theorem complete :
    (span (pattern doubled) 7 &&& ones 11510) = ones 11510 := by
  decide +kernel

private theorem present (i : Nat) (hi : i<11510) :
    ∃ d : Nat, d<128 ∧ (pattern doubled).testBit (i+d)=true := by
  have h := congrArg (fun a : Nat => a.testBit i) complete
  simp only [Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true] at h
  exact span_hit (k:=7) h

private theorem sync_base (n : Int) :
    ∃ i, n-130≤i ∧ i+3≤n ∧ Sync stock i := by
  let a := n-130
  let j := ((a+48705)%11510).toNat
  have hj : j<11510 := by unfold j;omega
  obtain ⟨d,hd,h⟩ := present j hj
  have bits (l : Nat) (hl : l≤3) :
      doubled.testBit (l+(j+d)) = stock (a+d+l) := by
    rw [stock_pair _ (by omega)]
    exact shifted (by unfold j;omega)
  rw [pattern,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_shiftRight,ones_bit,
      decide_eq_true (by omega : j+d<23020),bits 2 (by decide),bits 1 (by decide),
      bits 3 (by decide),← Nat.zero_add (j+d),bits 0 (by decide)] at h
  refine ⟨a+d,by unfold a;omega,by unfold a;omega,?_⟩
  simpa [Sync,and_assoc,and_left_comm,and_comm] using h

theorem sync (t : Nat) (n : Int) :
    ∃ i, n-130≤i ∧ i+3≤n ∧ Sync (right stock t) i := by
  obtain ⟨j,lo,hi,h⟩ := sync_base (n+9045*t)
  refine ⟨j-9045*t,by omega,by omega,?_⟩
  rw [Sync,rotated,rotated,rotated,rotated,
      show j-9045*t+9045*t=j by omega,
      show j-9045*t+1+9045*t=j+1 by omega,
      show j-9045*t+2+9045*t=j+2 by omega,
      show j-9045*t+3+9045*t=j+3 by omega]
  exact h

end Rule30.Diagonal.Packets.Mini

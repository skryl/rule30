import Rule30.CounterBranchField

/-!
A short periodicity and reset certificate. The lengths in the bit
masks count from zero and exclude the endpoint.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake
open Plan.Packed (ones ones_bit)

variable {w v p i j t : Nat}

def clip (w j : Nat) := w &&& ones j

theorem clip_eq (a : clip w j=clip v j) (l : i<j) : w.testBit i=v.testBit i := by
  have h := congrArg (fun b => b.testBit i) a
  simpa only [clip,Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true] using h

theorem agrees (a : clip w j=clip v j) : Agree (j-1:Int) (row w) (row v) := by
  intro k l
  by_cases h : k<0
  · simp [row,h]
  rw [row,row,if_neg h,if_neg h]
  exact clip_eq a (by omega)

theorem strip_eq (d : 3∣t) (a : clip (strip w t) j=clip v j) :
    Agree (j-1:Int) (ray (row w) t) (row v) := by
  intro k l
  by_cases h : k<0
  · obtain ⟨n,rfl⟩ := d
    rw [(below w).multiple n _ (by omega),row,row,if_pos h,if_pos h]
  have e := clip_eq (i:=k.toNat) a (by omega)
  rw [strip_bit,show (↑k.toNat:Int)=k by omega] at e
  rw [e,row,if_neg h]

def test (w p i j : Nat) : Bool :=
  decide (i<j) && decide (0<p) && decide (3∣p) &&
    (clip (strip w p) j == clip w j) &&
    ((strip w (p+p)).testBit j ^^ (strip w p).testBit j) &&
    (clip (seen w p ||| ones i) (j-1) == ones (j-1))

theorem checked (h : test w p i j=true) : Path (row w) p i j := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨l,hp⟩,d⟩,a⟩,f⟩,u⟩ := h
  refine ⟨resolve (strip_eq d a) hp ?_,by omega,?_⟩
  · intro e
    rw [strip_bit,strip_bit,Carrier.add,e _ (Int.le_refl _),Bool.xor_self] at f
    contradiction
  intro k lo hi
  have r := congrArg (fun b => Nat.testBit b k.toNat) u
  have z : k.toNat<j-1 := by omega
  have g : ¬ k.toNat<i := by omega
  simp only [clip,Nat.testBit_and,Nat.testBit_or,ones_bit,decide_eq_true z,
    decide_eq_false g,Bool.and_true,Bool.or_false] at r
  obtain ⟨t,l,m⟩ := signal r
  exact ⟨t,l,by rwa [show (↑k.toNat:Int)=k by omega] at m⟩

end Rule30.CounterBranch

import Rule30.CompassQueueFlareForkTap

/-! The first intervention gives another valid input to the
original parser. It reads 00, then 0, then the empty tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Fast (Top Clock)
open Binary (age parse Move Broken)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

def edited := Copy.flip (run (board true) 136) 202
def other (t : Nat) : Row := fun i => run edited (8*t) (i+136+↑(8*t:Nat))

theorem initial : Top (other 0) 42 (0x230f00d9702 ^^^ 1) := by
  intro i
  have q : Top (board true) 42 seed := mounted.upper
  have v := q.run 136 i
  rw [frame,show Ray.walk seed 136=0x230f00d9702 ^^^ 1 ^^^ 2^24 by decide +kernel,
    Nat.testBit_xor,Nat.testBit_two_pow] at v
  rw [show (↑(136:Nat):Int)=136 by decide] at v
  rw [other,show 8*0=0 by decide,run,Int.natCast_zero,Int.add_zero,edited,Copy.flip,v]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true,Bool.not_not]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem gap : Broken (clock true) (other 0) 13 12 42 := by
  have g : Top ((clock true).row 13) 42 0x230f00d9702 := by
    have q := mounted.upper.run 104
    rw [show Ray.walk seed 104=0x230f00d9702 by decide +kernel] at q
    exact q
  refine ⟨⟨?_,?_⟩,mounted.guard.1,by rw [mounted.guard.2];decide⟩
  · exact fun e => absurd ((initial 0).symm.trans (e.trans (g 0))) (by decide +kernel)
  intro j l
  obtain ⟨d,rfl⟩ : ∃d : Nat,j=42+↑d := ⟨(j-42).toNat,by omega⟩
  rw [initial d,g d,Nat.testBit_xor,
    show (1:Nat).testBit d=false from Nat.testBit_lt_two_pow
      (Nat.lt_of_le_of_lt (by omega : 1≤d) Nat.lt_two_pow_self),Bool.xor_false]

theorem intact (t : Nat) : Broken (clock true) (other t) (13+t) 12 42 := by
  have h : other t=frame (other 0) (8*t) := by
    funext i
    have k (u : Nat) (j : Int) : run (other 0) u j=run edited u (j+136) := by
      induction u generalizing j with
      | zero => simp [other,run]
      | succ u ih =>
        rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
        congr 2 <;> omega
    rw [frame,other,k,show i+↑(8*t:Nat)+136=i+136+↑(8*t:Nat) by omega]
  rw [h]
  exact gap.later t

private theorem size (k : Nat) : Binary.capacity (clock true) 2 k=3+k := by
  have h : (9:Nat).log2=3 := by
    have u := (Nat.le_log2 (n:=9) (k:=3) (by decide)).mpr (by decide)
    have v := (Nat.log2_lt (n:=9) (k:=4) (by decide)).mpr (by decide)
    omega
  rw [Binary.capacity,mounted.initial,h]
  omega

private theorem rawSize : (Fast.raw program).length=2 := by decide +kernel

theorem branch :
    let c := clock true
    (∀ k v,parse c 2 (other 0) k v=true ↔ k=1 ∧ v=[false,false]) ∧
    (∀ t,Move c [2] (other 0) t ↔ t=6) ∧
    (∀ k v,parse c 2 (other 6) k v=true ↔ k=2 ∧ v=[false]) ∧
    (∀ t,Move c [2] (other 6) t ↔ t=12) ∧
    (∀ k v,parse c 2 (other 18) k v=true ↔ k=3 ∧ v=[]) ∧
    (∀ t,¬Move c [2] (other 18) t) := by
  have g := intact 6
  have h := intact 18
  have e : [false,false].length≤Binary.capacity (clock true) 2 1 := by rw [size];decide
  have l : [false].length≤Binary.capacity (clock true) 2 2 := by rw [size];decide
  have f : Binary.bits (clock true) 2 1 [false,false]≤12 := by rw [Binary.bits,size];decide
  have k : Binary.bits (clock true) 2 2 [false]≤12 := by rw [Binary.bits,size];decide
  have u : Binary.bits (clock true) 2 3 []≤12 := by rw [Binary.bits,size];decide
  refine ⟨gap.compare rfl e f,?_,g.compare rfl l k,?_,h.compare rfl (Nat.zero_le _) u,
    h.terminal (j:=3) rfl [2] u⟩
  · have q := gap.live (j:=1) (b:=false) (u:=[false]) mounted.loaded rfl
      (by rw [rawSize];exact e) (by rw [rawSize];exact f)
    rw [show Fast.shape program=[2] by decide +kernel,
      show Binary.cost program 1 false [false]=6 by decide +kernel] at q
    exact q
  have q := g.live (j:=2) (b:=false) (u:=[]) mounted.loaded rfl
    (by rw [rawSize];exact l) (by rw [rawSize];exact k)
  rw [show Fast.shape program=[2] by decide +kernel,
    show Binary.cost program 2 false []=12 by decide +kernel] at q
  exact q

theorem control :
    let c := clock false
    (∀ t,Move c [2] (c.row 0) t ↔ t=3) ∧
    (∀ k v,parse c 2 (c.row 3) k v=true ↔ 1=k ∧ v=[]) ∧
    (∀ t,¬Move c [2] (c.row 3) t) := by
  have v := Binary.parsed (clock false) (n:=3) (m:=2) (j:=1) (u:=[]) rfl (by decide +kernel)
  refine ⟨Binary.rawMove (clock false) (loaded false) (n:=0) (k:=0) (b:=false)
      (w:=[]) rfl (by rw [Binary.capacity,Nat.zero_mul,Nat.add_zero];exact (Nat.le_log2 (n:=7) (k:=1) (by decide)).mpr (by decide)),v,?_⟩
  rintro t ⟨k,b,w,e,_⟩
  exact List.cons_ne_nil _ _ ((v k _).mp e).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork

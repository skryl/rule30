import Rule30.FourTimer

/-!
Two initial digits at 24 and −125. All higher digits are at
−829−500k. Each digit independently occupies one cell.
-/
namespace Rule30.Four
open Packet Plan.Packed
open Diamond (Digits)
open Forward (put)
open Forward.Cert (edited edit)
set_option exponentiation.threshold 1024

def header (u : Bool) := 0x3eac2000404452949652 ^^^ (u.toNat <<< 24)
def front (u v : Bool) := join 1 452 (timerRaw v) (header u)
def edge (k : Nat) : Int := -452-500*(k:Int)
def addr (k : Nat) := edge k-377

def seed (u v : Bool) (p : Digits) : Row := fun j =>
  if j < -452 then
    let i := (-j-453).toNat
    (raw (p (i/500))).testBit (499-i%500)
  else (front u v &&& ones 532).testBit (j+452).toNat

theorem head (u v : Bool) (p : Digits) :
    Has (seed u v p) (-452) 532 (front u v) := by
  intro i hi
  rw [seed,if_neg (by omega),Nat.testBit_and,ones_bit,
      show ((-452:Int)+↑i+452).toNat=i by omega]
  simp [hi]

theorem blank (u v : Bool) (p : Digits) (j : Int) (h : 80≤j) :
    seed u v p j=false := by
  simp [seed,show ¬j< -452 by omega,Nat.testBit_and,show ¬(j+452).toNat<532 by omega]

theorem packet (u v : Bool) (p : Digits) (k : Nat) :
    Has (seed u v p) (edge k-500) 500 (raw (p k)) := by
  intro i hi
  simp only [seed,if_pos (show edge k-500+↑i< -452 by unfold edge;omega),
    show (-(edge k-500+↑i)-453).toNat/500=k by unfold edge;omega,
    show 499-(-(edge k-500+↑i)-453).toNat%500=i by unfold edge;omega]

theorem literal (b : Bool) (i : Nat) :
    (raw b).testBit i=(if i=123 then b else stock.testBit i) := by
  by_cases h : i=123
  · subst i; cases b <;> decide
  have f : (b.toNat <<< 123).testBit i=false := by
    cases b
    · simp
    · rw [show (true.toNat <<< 123)=2^123 by decide,Nat.testBit_two_pow];simp [h,Ne.symm h]
  simp [raw,h,Nat.testBit_xor,f]

theorem original (u v : Bool) (p : Digits) (k : Nat) :
    seed u v p 24=u ∧ seed u v p (-125)=v ∧ seed u v p (addr k)=p k := by
  have a := head u v p 476 (by decide)
  have b := head u v p 327 (by decide)
  have c := packet u v p k 123 (by decide)
  rw [show edge k-500+↑(123:Nat)=addr k by unfold addr;omega] at c
  exact ⟨a.symm.trans (by cases u <;> cases v <;> decide),
    b.symm.trans (by cases u <;> cases v <;> decide),c.symm.trans (literal _ _)⟩

theorem locate (j : Int) (h : j< -452) :
    ∃ k i : Nat, i<500 ∧ j=edge k-500+i :=
  ⟨(-j-453).toNat/500,499-(-j-453).toNat%500,by omega,by unfold edge;omega⟩

def left (i : Int) := stock.testBit ((i+452)%500).toNat

theorem period (j : Int) : left (j-500)=left j := by
  rw [left,left,show (j-500+452)%500=(j+452)%500 by omega]

theorem fixed (u v : Bool) (p : Digits) (n : Nat) (h : ∀ k≥n,p k=false)
    (j : Int) (lt : j<edge n) : seed u v p j=left j := by
  obtain ⟨k,i,hi,e⟩ := locate j (by unfold edge at lt;omega)
  have ge : n≤k := by unfold edge at *;omega
  rw [left,show ((j+452)%500).toNat=i by unfold edge at e;omega,e,
      ← packet u v p k i hi,h _ ge]
  simp [raw]

theorem load_high (u v : Bool) (p : Digits) (k : Nat) (b : Bool) :
    seed u v (Twice.alter p k b)=put (seed u v p) (addr k) b := by
  funext j
  by_cases pos : -452≤j
  · rw [put,if_neg (by unfold addr edge;omega),seed,seed,if_neg (by omega),if_neg (by omega)]
  obtain ⟨l,i,hi,e⟩ := locate j (by omega)
  rw [put,e,← packet _ _ _ _ i hi,← packet _ _ _ _ i hi,Twice.alter]
  by_cases same : l=k
  · subst l
    rw [if_pos rfl,literal,literal]
    by_cases lo : i=123
    · subst i;rw [if_pos rfl,if_pos (by unfold addr;omega)]
    simp only [if_neg lo,if_neg (show edge k-500+↑i≠addr k by unfold addr;omega)]
  rw [if_neg same,if_neg (show edge l-500+↑i≠addr k by unfold addr edge;omega)]

private theorem change {u v x y b : Bool} (p : Digits) (i : Nat) (hi : i<532)
    (ok : agree 532 (edit (front u v) i b) (front x y)=true) :
    seed x y p=put (seed u v p) (-452+↑i) b := by
  have z := (edited (head u v p) i b).replace (Nat.le_refl _) ok
  funext j
  by_cases inside : -452≤j ∧ j<80
  · let l := (j+452).toNat
    have e := (head x y p l (by unfold l;omega)).symm.trans (z l (by unfold l;omega))
    rwa [show (-452:Int)+↑l=j by unfold l;omega] at e
  rw [put,if_neg (by omega)]
  by_cases h : j< -452
  · rw [seed,seed,if_pos h,if_pos h]
  rw [blank _ _ _ _ (by omega),blank _ _ _ _ (by omega)]

theorem load_low (u v x : Bool) (p : Digits) :
    seed x v p=put (seed u v p) 24 x :=
  change p 476 (by decide) (by cases u <;> cases v <;> cases x <;> decide)

theorem load_next (u v y : Bool) (p : Digits) :
    seed u y p=put (seed u v p) (-125) y :=
  change p 327 (by decide) (by cases u <;> cases v <;> cases y <;> decide)

end Rule30.Four

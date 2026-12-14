import Rule30.TwiceCore

/-!
A single raw input bit per digit. Every finitely supported input
starts with a fixed periodic left tail and a blank right tail.
-/
namespace Rule30.Twice
open Packet Plan.Packed
open Diamond (Digits)
open Forward (put)

def edge (k : Nat) : Int := -404*(k:Int)
def addr (k : Nat) : Int := edge k-281

def seed (u : Bool) (d : Digits) : Row := fun i =>
  if i<0 then
    let j := (-i-1).toNat
    (raw (d (j/404))).testBit (403-j%404)
  else (header u &&& ones 62).testBit i.toNat

theorem packet (u : Bool) (d : Digits) (k : Nat) :
    Has (seed u d) (edge k-404) 404 (raw (d k)) := by
  intro i hi
  simp only [seed,if_pos (show edge k-404+↑i<0 by unfold edge;omega),
    show (-(edge k-404+↑i)-1).toNat/404=k by unfold edge;omega,
    show 403-(-(edge k-404+↑i)-1).toNat%404=i by unfold edge;omega]

theorem reg (u : Bool) (d : Digits) : Has (seed u d) 0 62 (header u) := by
  intro i hi
  simp [seed,Nat.testBit_and,hi,show ¬(↑i:Int)<0 by omega]

theorem blank (u : Bool) (d : Digits) (j : Int) (h : 62≤j) :
    seed u d j=false := by
  simp [seed,show ¬j<0 by omega,Nat.testBit_and,show ¬j.toNat<62 by omega]

private theorem literal (b : Bool) (i : Nat) :
    (raw b).testBit i=(if i=123 then b else stock.testBit i) ∧
    (header b).testBit i=(if i=24 then b else (header false).testBit i) := by
  have f (n : Nat) (q : i≠n) (x : Bool) : (x.toNat <<< n).testBit i=false := by
    cases x
    · simp
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,q,Ne.symm q]
  by_cases h : i=123
  · subst i; cases b <;> decide
  by_cases l : i=24
  · subst i; cases b <;> decide
  simp [raw,header,h,l,Nat.testBit_xor,f _ h,f _ l]

theorem cells (u : Bool) (d : Digits) (k i : Nat) (hi : i<404) :
    seed u d (edge k-404+i)=(if i=123 then d k else stock.testBit i) :=
  ((packet u d k) i hi).symm.trans (literal _ _).1

theorem raw_input (u : Bool) (d : Digits) (k : Nat) :
    seed u d 24=u ∧ seed u d (addr k)=d k := by
  have a := ((reg u d) 24 (by decide)).symm.trans (literal _ _).2
  have b := cells u d k 123 (by decide)
  rw [show edge k-404+↑(123:Nat)=addr k by unfold addr;omega] at b
  exact ⟨a,b⟩

theorem locate (j : Int) (h : j<0) :
    ∃ k i : Nat, i<404 ∧ j=edge k-404+i :=
  ⟨(-j-1).toNat/404,403-(-j-1).toNat%404,by omega,by unfold edge;omega⟩

def left (i : Int) := stock.testBit (i%404).toNat

theorem period (j : Int) : left (j-404)=left j := by
  rw [left,left,show (j-404)%404=j%404 by omega]

theorem fixed (u : Bool) (d : Digits) (n : Nat) (h : ∀ k≥n,d k=false)
    (j : Int) (lt : j<edge n) : seed u d j=left j := by
  obtain ⟨k,i,hi,e⟩ := locate j (by unfold edge at lt;omega)
  have ge : n≤k := by unfold edge at *;omega
  rw [left,show (j%404).toNat=i by unfold edge at e;omega,e,
      ← packet u d k i hi,h _ ge]
  simp [raw]

def alter (d : Digits) (k : Nat) (b : Bool) : Digits :=
  fun i => if i=k then b else d i

theorem load_high (u : Bool) (d : Digits) (k : Nat) (b : Bool) :
    seed u (alter d k b)=put (seed u d) (addr k) b := by
  funext j
  by_cases pos : 0≤j
  · rw [put,if_neg (by unfold addr edge;omega),seed,seed,
        if_neg (by omega),if_neg (by omega)]
  obtain ⟨l,i,hi,e⟩ := locate j (by omega)
  rw [put,e,cells _ _ _ _ hi,cells _ _ _ _ hi,alter]
  unfold addr edge
  by_cases same : l=k
  · subst l
    rw [if_pos rfl]
    by_cases lo : i=123
    · subst i;rw [if_pos rfl,if_pos (by omega)]
    simp only [if_neg lo,if_neg (show -404*(k:Int)-404+↑i≠ -404*k-281 by omega)]
  rw [if_neg same,if_neg (show -404*(l:Int)-404+↑i≠ -404*k-281 by omega)]

theorem load_low (u v : Bool) (d : Digits) :
    seed v d=put (seed u d) 24 v := by
  funext j
  by_cases eq : j=24
  · rw [eq,put,if_pos rfl,(raw_input v d 0).1]
  rw [put,if_neg eq]
  by_cases pos : 0≤j
  · rw [seed,seed,if_neg (by omega),if_neg (by omega),Nat.testBit_and,Nat.testBit_and,
      (literal v _).2,(literal u _).2,if_neg (show j.toNat≠24 by omega),
      if_neg (show j.toNat≠24 by omega)]
  rw [seed,seed,if_pos (by omega),if_pos (by omega)]

end Rule30.Twice

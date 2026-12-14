import Rule30.FetchCore

/-!
One input site per data bit and one site for the first selector.
The common left tail consists of a single 458-cell repeated word.
-/
namespace Rule30.Fetch
open Packet Plan.Packed
open Forward (put)

def edge (k : Nat) : Int := -458*(k:Int)
def lower (k : Nat) := edge k-267
def upper (k : Nat) := edge k-199
def fresh (k : Nat) := edge k-234

def seed (s : Bool) (p : Tape) : Row := fun j =>
  if j<0 then
    let i := (-j-1).toNat
    (raw (p (i/458))).testBit (457-i%458)
  else (header s &&& ones 38).testBit j.toNat

theorem packet (s : Bool) (p : Tape) (k : Nat) :
    Has (seed s p) (edge k-458) 458 (raw (p k)) := by
  intro i hi
  simp only [seed,if_pos (show edge k-458+↑i<0 by unfold edge;omega),
    show (-(edge k-458+↑i)-1).toNat/458=k by unfold edge;omega,
    show 457-(-(edge k-458+↑i)-1).toNat%458=i by unfold edge;omega]

theorem reg (s : Bool) (p : Tape) : Has (seed s p) 0 38 (header s) := by
  intro i hi
  simp [seed,Nat.testBit_and,hi,show ¬(↑i:Int)<0 by omega]

theorem blank (s : Bool) (p : Tape) (j : Int) (h : 38≤j) :
    seed s p j=false := by
  simp [seed,show ¬j<0 by omega,Nat.testBit_and,show ¬j.toNat<38 by omega]

theorem literal (d : Pair) (s : Bool) (i : Nat) :
    (raw d).testBit i=
      (if i=191 then d.1 else if i=259 then d.2 else stock.testBit i) ∧
    (header s).testBit i=(if i=25 then s else (header false).testBit i) := by
  by_cases h : i=191
  · subst i;rcases d with ⟨a,b⟩;cases a <;> cases b <;> cases s <;> decide
  by_cases l : i=259
  · subst i;rcases d with ⟨a,b⟩;cases a <;> cases b <;> cases s <;> decide
  by_cases k : i=25
  · subst i;rcases d with ⟨a,b⟩;cases a <;> cases b <;> cases s <;> decide
  have f (n : Nat) (q : i≠n) (x : Bool) : (x.toNat <<< n).testBit i=false := by
    cases x
    · simp
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,q,Ne.symm q]
  simp [raw,header,h,l,k,Nat.testBit_xor,f _ h,f _ l,f _ k]

theorem cells (s : Bool) (p : Tape) (k i : Nat) (hi : i<458) :
    seed s p (edge k-458+i)=
      (if i=191 then (p k).1 else if i=259 then (p k).2 else stock.testBit i) :=
  ((packet s p k) i hi).symm.trans (literal _ s _).1

theorem original (s : Bool) (p : Tape) (k : Nat) :
    seed s p 25=s ∧ seed s p (lower k)=(p k).1 ∧ seed s p (upper k)=(p k).2 := by
  have a := ((reg s p) 25 (by decide)).symm.trans (literal (p 0) _ _).2
  have b := cells s p k 191 (by decide)
  have c := cells s p k 259 (by decide)
  rw [show edge k-458+↑(191:Nat)=lower k by unfold lower;omega] at b
  rw [show edge k-458+↑(259:Nat)=upper k by unfold upper;omega] at c
  exact ⟨a,b,c⟩

theorem locate (j : Int) (h : j<0) :
    ∃ k i : Nat, i<458 ∧ j=edge k-458+i :=
  ⟨(-j-1).toNat/458,457-(-j-1).toNat%458,by omega,by unfold edge;omega⟩

def left (i : Int) := stock.testBit (i%458).toNat

theorem period (j : Int) : left (j-458)=left j := by
  rw [left,left,show (j-458)%458=j%458 by omega]

theorem fixed (s : Bool) (p : Tape) (n : Nat) (h : ∀ k≥n,p k=(false,false))
    (j : Int) (lt : j<edge n) : seed s p j=left j := by
  obtain ⟨k,i,hi,e⟩ := locate j (by unfold edge at lt;omega)
  have ge : n≤k := by unfold edge at *;omega
  rw [left,show (j%458).toNat=i by unfold edge at e;omega,e,
      ← packet s p k i hi,h _ ge]
  simp [raw]

def alter (p : Tape) (k : Nat) (d : Pair) : Tape :=
  fun i => if i=k then d else p i

theorem load (s : Bool) (p : Tape) (k : Nat) (a b : Bool) :
    seed s (alter p k (a,b))=put (put (seed s p) (lower k) a) (upper k) b := by
  funext j
  unfold lower upper
  by_cases pos : 0≤j
  · have h : edge k≤0 := by unfold edge;omega
    rw [put,if_neg (by omega),put,if_neg (by omega),seed,seed,if_neg (by omega),if_neg (by omega)]
  obtain ⟨l,i,hi,e⟩ := locate j (by omega)
  rw [put,put,e,cells _ _ _ _ hi,cells _ _ _ _ hi,alter]
  unfold edge
  by_cases same : l=k
  · subst l
    rw [if_pos rfl]
    by_cases lo : i=191
    · subst i;rw [if_pos rfl,if_neg (by omega),if_pos (by omega)]
    by_cases up : i=259
    · subst i;rw [if_neg (by decide),if_pos rfl,if_pos (by omega)]
    simp only [if_neg lo,if_neg up,if_neg (show -458*(k:Int)-458+↑i≠ -458*k-199 by omega),
      if_neg (show -458*(k:Int)-458+↑i≠ -458*k-267 by omega)]
  rw [if_neg same,if_neg (show -458*(l:Int)-458+↑i≠ -458*k-199 by omega),
    if_neg (show -458*(l:Int)-458+↑i≠ -458*k-267 by omega)]

theorem source (s t : Bool) (p : Tape) : seed t p=put (seed s p) 25 t := by
  funext j
  by_cases eq : j=25
  · rw [eq,put,if_pos rfl,(original t p 0).1]
  rw [put,if_neg eq]
  by_cases pos : 0≤j
  · rw [seed,seed,if_neg (by omega),if_neg (by omega),Nat.testBit_and,Nat.testBit_and,
      (literal (p 0) t _).2,(literal (p 0) s _).2,if_neg (show j.toNat≠25 by omega),
      if_neg (show j.toNat≠25 by omega)]
  rw [seed,seed,if_pos (by omega),if_pos (by omega)]

end Rule30.Fetch

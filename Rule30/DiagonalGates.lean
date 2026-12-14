import Rule30.GrowingSignal
import Rule30.Register

/-!
All 16 gates, on the same two input sites and a 22-cell patch.
The output and its complement are both present in every new block
of the growing diagonal word, indefinitely. The short code table is
a witness from diagonal_fast, verified here without relying on the search.
-/
namespace Rule30.Diagonal.Gates
open GrowingWord Sections Carrier

/-- Low bit first, from site 0 to -21. Bits four and five are free. -/
def code (g : Fin 16) : Nat :=
  match g.val with
  | 0 => 1739200 | 1 => 1855626 | 2 => 1705160 | 3 => 1740360
  | 4 => 1740034 | 5 => 1857354 | 6 => 1705152 | 7 => 1740352
  | 8 => 1740040 | 9 => 1857348 | 10 => 1851850 | 11 => 1784520
  | 12 => 1740036 | 13 => 1784904 | 14 => 1784456 | _ => 1784448

def field (g : Fin 16) (a b : Bool) (k : Nat) :=
  if k=4 then a else if k=5 then b else (code g).testBit k

/-- Left tail in the absolute phase the carrier has on tick 4. -/
def left (i : Int) := (0x2987 : Nat).testBit ((-i)%14).toNat

def row (g : Fin 16) (a b : Bool) : Row := fun i =>
  if 0 < i then false else if i ≤ -22 then left i else field g a b (-i).toNat

variable (g : Fin 16) (a b : Bool)

theorem data : row g a b (-4) = a ∧ row g a b (-5) = b := ⟨rfl,rfl⟩

theorem separate (c d : Bool) (i : Int) (ha : i ≠ -4) (hb : i ≠ -5) :
    row g a b i = row g c d i := by
  unfold row field
  split
  · rfl
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem blank : Blank (row g a b) := fun i hi => by rw [row,if_pos hi]

private theorem left_ray : left = ray base 4 := by
  have table (i : Fin 14) : left i.val = ray base 4 i.val := by
    decide +revert +kernel
  funext j
  let z : Fin 14 := ⟨(j%14).toNat, by omega⟩
  have eq : j%14 = (z.val:Int)%14 := by unfold z; simp only; omega
  rw [spaced _ j z.val eq,← table]
  unfold left
  congr 2 <;> omega

private theorem far : Agree (-22) (ray (row g a b) 10) base := by
  have e : Agree (-22) (row g a b) left := by
    intro i hi
    rw [row,if_neg (by omega),if_pos hi]
  have p := e.after 10
  rw [left_ray,← Carrier.add] at p
  have r : ray base (4+10) = base := by
    have v : ray base 7 = base := source.cycle
    rw [show 4+10=7+7 by decide,Carrier.add,v,v]
  rwa [r] at p

def carry (g : Fin 16) (a b : Bool) : Digit :=
  (sample (row g a b) 10 1,sample (row g a b) 10 2)

set_option maxHeartbeats 4000000 in
private theorem table :
    (∀ i : Fin 22, sample (row g a b) 10 (-↑i.val) = base (-↑i.val)) ∧
    append (more (carry g a b)) stock = pulse (Register.eval g a b) := by
  have check (u : Fin 16) (v w : Bool) :
      (∀ i : Fin 22, sample (row u v w) 10 (-↑i.val) = base (-↑i.val)) ∧
      more (carry u v w) =
        [(!(Register.eval u v w),true),(Register.eval u v w,true),two,two] := by
    decide +revert +kernel
  exact ⟨(check g a b).1,congrArg (fun l => append l stock) (check g a b).2⟩

theorem ready : Agree 0 (ray (row g a b) 10) base := by
  intro i hi
  by_cases lt : i ≤ -22
  · exact far g a b i lt
  have h := (table g a b).1 ⟨(-i).toNat,by omega⟩
  simpa only [sample_eq,show -(↑(-i).toNat : Int) = i by omega] using h

theorem stock_at : drop (pairAt (row g a b) 0) 10 = stock := by
  funext i
  have e := (ready g a b).after i
  have v := source_label i
  change Commands.pair (ray base i) 0 = _ at v
  rw [← v,drop,pairAt]
  simp only [Nat.zero_add,Int.ofNat_zero,Int.mul_zero,Carrier.add,Commands.pair,
    Int.neg_zero]
  rw [e _ (by decide),e _ (by decide)]

theorem launch : drop (pairAt (row g a b) 1) 10 = pulse (Register.eval g a b) := by
  have c : Sweep.carry (pairAt (row g a b) 1) 10 = carry g a b := by
    rw [carry,sample_eq,sample_eq]
    rfl
  rw [show 1=0+1 by decide,(blank g a b).advance,scan_drop,stock_at,
    ← (blank g a b).advance,c,fresh]
  exact (table g a b).2

theorem pulse_at (n : Nat) :
    drop (pairAt (row g a b) (1+n)) (10+4*n) = pulse (Register.eval g a b) :=
  relay (blank g a b) (launch g a b) n

theorem outputs (n : Nat) :
    run (row g a b) (11+5*n) (-10-3*(n:Int)) = !(Register.eval g a b) ∧
    run (row g a b) (12+5*n) (-11-3*(n:Int)) = Register.eval g a b := by
  have h := signal _ (a:=!(Register.eval g a b)) (pulse_at g a b n)
  rw [show 1+n+(10+4*n)+1=12+5*n by omega,
    show 1+n+(10+4*n)=11+5*n by omega,
    show (↑(1+n):Int)-↑(10+4*n)-1= -10-3*↑n by omega,
    show (↑(1+n):Int)-↑(10+4*n)-2= -11-3*↑n by omega] at h
  exact h
end Rule30.Diagonal.Gates

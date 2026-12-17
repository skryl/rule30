import Rule30.ForwardLoomWeaveResult

/-!
A 17-cell word separates a leading pulse from every untouched
weigh block. The check includes every possible straddling of
two consecutive blocks. Each bit of a mask tests one start.
-/
namespace Rule30.ClockLimit
open ForwardLoom.Weave Block
open HiddenTile (Strip)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def Mark (x : Row) (j : Int) := Strip x j 17 (tip false)

def sieve (w : Nat) : Nat → Nat
  | 0 => 2^1401-1
  | n+1 => sieve w n &&& ((w >>> n) ^^^
      (if (tip false).testBit n then 0 else 2^1401-1))

def double (p : Nat) :=
  (field weigh (p+27))%2^1401 ||| (field weigh p <<< 1401)

theorem absent : ∀ p : Fin 34, sieve (double p) 17 = 0 := by decide +kernel

theorem sound {w d n : Nat} (hd : d<1401)
    (h : ∀ i<n, w.testBit (d+i)=(tip false).testBit i) :
    (sieve w n).testBit d=true := by
  induction n with
  | zero => rw [sieve,Nat.testBit_two_pow_sub_one];exact decide_eq_true hd
  | succ n ih =>
    rw [sieve,Nat.testBit_and,ih (fun i hi => h i (by omega)),Bool.true_and,
      Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm n,h n (by omega)]
    cases e : (tip false).testBit n
    · rw [Bool.false_xor,if_neg (by decide : ¬false=true)]
      exact (Nat.testBit_two_pow_sub_one 1401 d).trans (decide_eq_true hd)
    · simp

theorem avoid (p d : Nat) (hd : d<1401)
    (h : ∀ i<17, (double p).testBit (d+i)=(tip false).testBit i) : False := by
  have e := absent ⟨p%34,by omega⟩
  dsimp only [double,field] at e
  rw [Nat.mod_mod,show (p%34+27)%34=(p+27)%34 by omega] at e
  have z := sound hd h
  rw [show sieve (double p) 17=0 from e] at z
  simp at z

def train (n : Nat) := List.replicate n weigh

theorem safe {x : Row} {p : Nat} {j : Int} (h : Strip x j 1401 (field weigh (p+27)))
    {d : Nat} (hd : d<1401)
    (e : ∀ i : Nat, i<17 → 1401≤d+i →
      x (j+↑(d+i))=(field weigh p).testBit (d+i-1401)) : ¬Mark x (j+↑d) := by
  intro z
  apply avoid p d hd
  intro i hi
  rw [←z i hi,show j+↑d+↑i=j+↑(d+i) by omega,double,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  by_cases l : d+i<1401
  · rw [h _ l]
    simp [l,show ¬(d+i≥1401) by omega]
  rw [e _ hi (by omega)]
  simp [l,show d+i≥1401 by omega]

/-- Exactly the blocks that intersect the detector or lie below it. -/
def depth (r : Nat) := (r+16)/1401+1

theorem clear {x : Row} {p r : Nat}
    (h : Cold x (1401*↑(depth r)) p (train (depth r))) :
    ¬Mark x (↑r) := by
  let m := (r+16)/1401
  change Cold x (1401*↑(m+1:Nat)) p (List.replicate (m+1) weigh) at h
  rw [List.replicate_succ,Cold,show span weigh=1401 by rfl,
    show (1401:Int)*↑(m+1:Nat)-↑(1401:Nat) = 1401*↑m by omega] at h
  have z : 1401*m ≤ r+16 ∧ r+16<1401*(m+1) := by unfold m;omega
  by_cases l : 1401*m≤r
  · have f : Strip x (1401*↑m) 1401 (field weigh (p+7+27)) := by
      rw [field,show (p+7+27)%34=p%34 by omega]
      exact h.1
    rw [show (r:Int)=1401*↑m+↑(r-1401*m) by omega]
    exact safe f (by omega) (by intro i hi lo;omega)
  have pos : 0<m := by omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hs] at h l z
  clear hs pos m
  let m := s
  have f := h.2
  rw [List.replicate_succ,Cold,show span weigh=1401 by rfl,
    show (1401:Int)*↑(m+1:Nat)-↑(1401:Nat) = 1401*↑m by omega] at f
  rw [show (r:Int)=1401*↑m+↑(r-1401*m) by omega]
  apply safe (p:=p) f.1 (by omega)
  intro i hi lo
  rw [show (1401:Int)*↑m+↑(r-1401*m+i)=
    1401*↑(m+1:Nat)+↑(r-1401*m+i-1401) by omega]
  exact h.1 _ (by omega)

end Rule30.ClockLimit

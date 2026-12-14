import Rule30.PacketSupplyRun

/-!
A general spatial closing principle for Rule 30. A translated return
on a left half-row moving at any speed slower than the rightmost
causal ray forces an eventual spatial period on the left. The proof
uses left permutivity to determine one more bit at a time.
-/
namespace Rule30.Diagonal.Packets.Spatial
open Ground (right)
open Plan.Packed (pack pack_lt pack_bit)

variable {r q : Row} {i j : Int} {t : Nat}

theorem cone (e : ∀ l : Nat, l≤2*t → r (i+l) = q (j+l)) :
    right r t i = right q t j := by
  induction t generalizing i j with
  | zero =>
    simpa [right,run] using e 0 (by omega)
  | succ t ih =>
    rw [Ground.step,Ground.step]
    have a (d : Nat) (hd : d≤2) : right r t (i+d) = right q t (j+d) := by
      apply ih
      intro l hl
      have h := e (d+l) (by omega)
      rwa [Int.natCast_add,← Int.add_assoc,← Int.add_assoc] at h
    rw [show right r t i = right q t j from ih (fun l hl => e l (by omega)),
      show right r t (i+1) = right q t (j+1) from a 1 (by decide),
      show right r t (i+2) = right q t (j+2) from a 2 (by decide)]

theorem cancel (e : ∀ l : Nat, 0<l → l≤2*t → r (i+l) = q (j+l))
    (h : right r t i = right q t j) : r i = q j := by
  induction t generalizing i j with
  | zero => simpa [right,run] using h
  | succ t ih =>
    have a (d : Nat) (hd : 0<d) (le : d≤2) :
        right r t (i+d) = right q t (j+d) := by
      apply cone
      intro l hl
      have h := e (d+l) (by omega) (by omega)
      rwa [Int.natCast_add,← Int.add_assoc,← Int.add_assoc] at h
    rw [Ground.step,Ground.step,show right r t (i+1) = right q t (j+1) from
      a 1 (by decide) (by decide),show right r t (i+2) = right q t (j+2) from
      a 2 (by decide) (by decide)] at h
    apply ih (fun l hl le => e l hl (by omega))
    simpa [localRule,Bool.xor_left_inj] using h

/-- A leftward continuation can be determined from the next w bits. -/
def Determined (r : Row) (a : Int) (w : Nat) :=
  ∀ i ≤ a, ∀ j ≤ a, (∀ k : Nat, 0<k → k≤w → r (i+k) = r (j+k)) → r i = r j

theorem determines {s d : Nat} {a : Int} (pos : 0<d) (fit : d+2*s ≤ 2*t)
    (h : ∀ i ≤ a, right r t i = right r s (i+d)) : Determined r a (2*t) := by
  intro i hi j hj e
  apply cancel e
  rw [h i hi,h j hj]
  apply cone
  intro l hl
  have b := e (d+l) (by omega) (by omega)
  rwa [Int.natCast_add,← Int.add_assoc,← Int.add_assoc] at b

def Repeats (r : Row) (a : Int) (bound : Nat) :=
  ∃ s p : Nat, 0<p ∧ s+p≤bound ∧ ∀ i ≤ a-s, r (i-p) = r i

theorem Determined.repeats {a : Int} {w : Nat} (h : Determined r a w) :
    Repeats r a (2^w) := by
  let f (k l : Nat) := r (a-k+(l+1))
  obtain ⟨i,j,lt,le,e⟩ := Cascade.duplicate (2^w) (fun k => pack (f k) w)
    (fun k => pack_lt _ _)
  have start (l : Nat) (pos : 0<l) (hl : l≤w) :
      r (a-j+l) = r (a-i+l) := by
    have b := congrArg (fun n => n.testBit (l-1)) e
    dsimp only at b
    rw [pack_bit,pack_bit] at b
    simp only [decide_eq_true (show l-1<w by omega),Bool.true_and,f] at b
    rw [show (↑(l-1:Nat):Int)+1=↑l by omega] at b
    exact b.symm
  have step (k : Nat) :
      ∀ l : Nat, 0<l → l≤w → r (a-j-k+l) = r (a-i-k+l) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      intro l pos hl
      by_cases one : l=1
      · rw [one,show a-j-↑(k+1:Nat)+↑(1:Nat)=a-j-k by omega,
            show a-i-↑(k+1:Nat)+↑(1:Nat)=a-i-k by omega]
        exact h _ (by omega) _ (by omega) ih
      rw [show a-j-↑(k+1:Nat)+l=a-j-k+↑(l-1:Nat) by omega,
          show a-i-↑(k+1:Nat)+l=a-i-k+↑(l-1:Nat) by omega]
      exact ih _ (by omega) (by omega)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro b hb
  let k := (a-i-b).toNat
  have e := h _ (by omega) _ (by omega) (step k)
  rwa [show a-j-k=b-↑(j-i:Nat) by unfold k;omega,show a-i-k=b by unfold k;omega] at e

end Rule30.Diagonal.Packets.Spatial

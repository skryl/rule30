import Rule30.Quad.GliderTableTile

/-!
A lookup exposes two separate literal inputs. Changing either
leaves the lower half-line unchanged and the unused input intact.
A diagnostic redirect changes exactly one selector at the handoff.
-/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below)

def put (x : Row) (j : Int) (a b : Bool) :=
  Courier.set (Courier.set x (j+2688) a) (j+2735) b

variable {x y : Row} {j : Int} {a b c d q v : Bool} {t : Nat} {u : Nat → Bool}

theorem putBits (x : Row) (j : Int) (a b : Bool) :
    put x j a b (j+2688)=a ∧ put x j a b (j+2735)=b ∧
    ∀ i,i≠j+2688 → i≠j+2735 → put x j a b i=x i := by
  refine ⟨?_,?_,?_⟩
  · rw [put,Courier.set,if_neg (by omega),Courier.set,if_pos rfl]
  · rw [put,Courier.set,if_pos rfl]
  intro i lo hi
  rw [put,Courier.set,if_neg hi,Courier.set,if_neg lo]

private theorem absent (b : Bool) (i k : Nat) (ne : i≠k) :
    (b.toNat <<< k).testBit i=false := by
  cases b <;> simp [Nat.one_shiftLeft,Nat.testBit_two_pow,ne,Ne.symm ne]

theorem Stored.load (h : Stored x j a b) (c d : Bool) : Stored (put x j c d) j c d := by
  obtain ⟨r,s,f⟩ := putBits x j c d
  intro i hi
  by_cases e : i=2688
  · rw [e,show j+↑(2688:Nat)=j+2688 by omega,r]
    cases c <;> cases d <;> decide +kernel
  by_cases l : i=2735
  · rw [l,show j+↑(2735:Nat)=j+2735 by omega,s]
    cases c <;> cases d <;> decide +kernel
  rw [f _ (by omega) (by omega),←h _ hi]
  simp only [table,Nat.testBit_xor,absent _ _ _ e,absent _ _ _ l]

theorem Stored.original (h : Stored x j a b) : put x j a b=x := by
  funext i
  obtain ⟨l,r,k⟩ := putBits x j a b
  by_cases m : i=j+2688
  · rw [m,l,h.bits.1]
  by_cases n : i=j+2735
  · rw [n,r,h.bits.2.1]
  exact k i m n

theorem Port.keep (h : Port x (j+2753) q) (a b : Bool) : Port (put x j a b) (j+2753) q := by
  intro i hi
  rw [(putBits ..).2.2 _ (by omega) (by omega)]
  exact h _ hi

theorem Tape.keep (h : Tape x j t u) (g : Below y x j) : Tape y j t u := by
  intro i k hk
  rw [g _ (by unfold slot;omega)]
  exact h i k hk

theorem Stable.equal {r : Nat} (h : Stable x j r t) (g : Stable y j r t)
    (a : Below x y j) : Below (frame x t) (frame y t) j := by
  induction t with
  | zero => rwa [origin,origin]
  | succ t ih =>
    have z := ih (fun i hi => h i (by omega)) (fun i hi => g i (by omega))
    have eq (i : Nat) (hi : i<2) := (h t (by omega) i hi).symm.trans (g t (by omega) i hi)
    rw [add,add]
    exact ((z.next (by simpa using eq 0 (by decide))).next (eq 1 (by decide))).tick.mono (by omega)

end Rule30.Quad.Glider.Table

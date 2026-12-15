import Rule30.HiddenTileCheck

/-!
The front passes three intact tiles every 68 ticks. In the rightward
frame that is 78 rays towards the left, or ten sites west in the
ordinary row. Two phases expose opposite bits.
-/
namespace Rule30.HiddenTile
open Ruler (frame)

def Ready (x : Row) (j : Int) : Prop :=
  Fresh x j 0 ∧ (stage 68).On x j

def triple : Nat := 0x1ca53f47294fd1ca53f4

theorem triplet : ∀ i : Fin 78, triple.testBit i.val =
    (tile false).testBit (i.val%26) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem align : ∀ i : Fin (stage 68).count,
    i.val < (stage 0).count ∧
    (stage 0).width i.val=(stage 68).width i.val+78 ∧
    (stage 0).value i.val=2^78 * (stage 68).value i.val + triple := by
  decide +kernel

theorem left {x : Row} {j : Int} (h : Fresh x j 0)
    {n : Int} (pos : 0≤n) (period : n%26=0) : Fresh x (j-n) 0 := by
  intro i hi
  rw [h i (by omega),lane,lane,show (i-(j-n))%26=(i-j)%26 by omega]

theorem Ready.enter {x : Row} {j : Int} (h : Ready x j) :
    Fresh x (j-78) 0 ∧ (stage 0).On x (j-78) := by
  obtain ⟨fresh,i,hi,a⟩ := h
  obtain ⟨b,c,d⟩ := align ⟨i,hi⟩
  refine ⟨left fresh (by decide) (by decide),i,b,?_⟩
  change (stage 0).width i=(stage 68).width i+78 at c
  change (stage 0).value i=2^78 * (stage 68).value i + triple at d
  intro k hk
  rw [c] at hk
  rw [d,Nat.testBit_two_pow_mul_add _ (show triple<2^78 by decide)]
  split
  next l =>
    have u : triple.testBit k=(tile false).testBit (k%26) := triplet ⟨_,l⟩
    rw [fresh _ (by omega),u,lane,show ((j-78+↑k-j)%26).toNat=k%26 by omega]
    rfl
  next l =>
    rw [show j-78+↑k=j+↑(k-78) by omega]
    exact a _ (by omega)

theorem Ready.strip {x : Row} {j : Int} (h : Ready x j) (t : Nat) (ht : t≤68) :
    Fresh (frame x t) (j-78) t ∧ (stage t).On (frame x t) (j-78) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.enter
  | succ t ih => exact Stage.close (verified ⟨t,by omega⟩) (ih (by omega))

theorem Ready.next {x : Row} {j : Int} (h : Ready x j) :
    Ready (frame x 68) (j-78) := h.strip 68 (by decide)

theorem Ready.travel {x : Row} {j : Int} (h : Ready x j) (n : Nat) :
    Ready (frame x (68*n)) (j-78*n) := by
  induction n with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ, Ruler.add,show j-78*↑(n+1)=j-78*↑n-78 by omega]
    exact ih.next

theorem early : ∀ i : Fin (stage 68).count,
    5 < (stage 68).width i.val ∧ ((stage 68).value i.val).testBit 5=false := by
  decide +kernel

theorem late : ∀ i : Fin (stage 17).count,
    57 < (stage 17).width i.val ∧ ((stage 17).value i.val).testBit 57=true := by
  decide +kernel

theorem Ready.zero {x : Row} {j : Int} (h : Ready x j) : x (j+5)=false := by
  obtain ⟨i,hi,a⟩ := h.2
  obtain ⟨u,v⟩ := early ⟨_,hi⟩
  exact (a 5 u).trans v

theorem Ready.one {x : Row} {j : Int} (h : Ready x j) : frame x 17 (j-21)=true := by
  obtain ⟨i,hi,a⟩ := (h.strip 17 (by decide)).2
  obtain ⟨u,v⟩ := late ⟨_,hi⟩
  rw [show j-21=j-78+↑(57:Nat) by omega]
  exact (a 57 u).trans v

end Rule30.HiddenTile

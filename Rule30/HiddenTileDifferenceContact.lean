import Rule30.HiddenTileDifferenceGap

/-!
Check the last contact against every possible seam prefix and both
values of each needed extra bit. A tied pulse produces no marker
in those ten ticks and extends the alternating stripe up to site −4.
The idle clock, in contrast, produces the marker six ticks later.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece

def seed : Nat := 0x10555
def good (k p : Nat) :=
  decide (21≤k ∧ (∀ t : Fin 10,
    (roll (2^18*p+seed) t.val >>> (21-t.val))%2^9≠mark) ∧
    roll (2^18*p+seed) 10%2^19=0x55555)

def check : Nat → Nat → Nat → Bool
  | 0, k, p => good k p
  | fuel+1, k, p =>
    if 21≤k then good k p
    else check fuel (k+1) (p%2^k) && check fuel (k+1) (2^k+p%2^k)

set_option maxHeartbeats 12000000 in
theorem checked : ∀ i : Fin seam.count, check 2 (seam.width i.val) (seam.value i.val)=true := by
  decide +kernel

theorem idle :
    (∀ u : Fin 16, (roll (2^18*body middle 0+seed) u.val >>> (21-u.val))%2^9≠mark) ∧
    (roll (2^18*body middle 0+seed) 16 >>> 5)%2^9=mark := by
  decide +kernel

variable {x : Row} {j : Int} {k p : Nat}

theorem finish {fuel : Nat} (a : check fuel k p=true) (h : Strip x j k p) :
    ∃ n w, Strip x j n w ∧ good n w=true := by
  induction fuel generalizing k p with
  | zero => exact ⟨k,p,h,a⟩
  | succ fuel ih =>
    rw [check] at a
    split at a
    · exact ⟨k,p,h,a⟩
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    exact h.branch.elim (ih l) (ih r)

theorem history (h : Strip x j k p) (u : Nat) :
    Strip (frame x u) j (k-2*u) (roll p u) := by
  induction u with
  | zero => rw [Ruler.origin];exact h
  | succ u ih =>
    rw [show k-2*(u+1)=k-2*u-2 by omega]
    exact ih.next

theorem tied (a : Strip x (j-18) 18 seed) (h : seam.On x j) :
    (∀ u : Nat, u<10 → ¬Strip (frame x u) (j+3-↑u) 9 mark) ∧
    Strip (frame x 10) (j-18) 19 0x55555 := by
  obtain ⟨i,hi,g⟩ := h
  obtain ⟨n,p,l,r⟩ := finish (checked ⟨i,hi⟩) g
  rw [good,decide_eq_true_eq] at r
  obtain ⟨e,y,z⟩ := r
  have f : ∀ u : Nat, Strip (frame x u) (j-18) (18+n-2*u) (roll (2^18*p+seed) u) := history (join a l (by decide))
  constructor
  · intro u hu bad
    have b := window (f u) (by omega) (by omega) bad
    rw [show (j+3-↑u-(j-18)).toNat=21-u by omega] at b
    exact y ⟨u,hu⟩ b
  exact (f 10).trim (by omega) z

theorem late (a : Strip x (j-18) 18 seed) (h : Strip x j 78 (body middle 0)) :
    (∀ u : Nat, u<16 → ¬Strip (frame x u) (j+3-↑u) 9 mark) ∧
    Strip (frame x 16) (j+3-↑(16:Nat)) 9 mark := by
  have f : ∀ u : Nat, Strip (frame x u) (j-18) (96-2*u) (roll (2^18*body middle 0+seed) u) := history (join a h (by decide))
  constructor
  · intro u hu bad
    have b := window (f u) (by omega) (by omega) bad
    rw [show (j+3-↑u-(j-18)).toNat=21-u by omega] at b
    exact idle.1 ⟨u,hu⟩ b
  intro i hi
  rw [show j+3-↑(16:Nat)+↑i=j-18+↑(5+i) by omega,(f 16) (5+i) (by omega)]
  have b := congrArg (fun p : Nat => p.testBit i) idle.2
  dsimp only at b
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,Bool.true_and] at b
  exact b

end Rule30.HiddenTile.Difference

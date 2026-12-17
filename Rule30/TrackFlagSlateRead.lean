import Rule30.TrackFlagSlateSerial

/-! One square occupies 16·n² successive bits. Its final bit is
the only possible time for a report. The receiver is immediately
ready for another square, regardless of whether the check passed. -/
namespace Rule30.TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2200000

def span (n : Nat) := 16*(n*n)
def channel (n x : Nat) (f : Nat → Pipe p) (g : Nat → Bool) :=
  ∀j,j<span n → feed (f j) (wire n x j)=(f (j+1),g j)

variable {p : CTS.Program} {n x k : Nat} {f : Nat → Pipe p} {g : Nat → Bool}

theorem pulledPacket (h : channel n x f g) (l : k<n*n)
    (a : f (16*k)=ready (f (16*k)).core) :
    let z := packet n x k
    let q := unpack (f (16*k)).core z
    f (16*(k+1))=ready q ∧
      (g (16*k+15)=true ↔ k+1=n*n ∧ clean q) ∧
      ∀j,j<15 → g (16*k+j)=false := by
  have r := complete (fun j => f (16*k+j)) (fun j => g (16*k+j)) (bounded n x k) a (by
    intro j m
    have t := h (16*k+j) (by unfold span;omega)
    rw [wire,show (16*k+j)/16=k by omega,show (16*k+j)%16=j by omega] at t
    simpa only [Nat.add_assoc] using t)
  dsimp only at r ⊢
  rw [(fields n x k (f 0).core).2] at r
  rw [Nat.mul_succ]
  exact r

theorem aligned (h : channel n x f g) (a : f 0=ready (f 0).core)
    (l : k≤n*n) : f (16*k)=ready (f (16*k)).core := by
  induction k with
  | zero => simpa using a
  | succ k ih =>
    have y := (pulledPacket h (k:=k) (by omega) (ih (by omega))).1
    rw [y]
    rfl

theorem received (h : channel n x f g) (a : f 0=ready (f 0).core)
    (l : 0<n) (i : Nat) (u : i<span n) :
    g i=true ↔ i+1=span n ∧ accepts p n x := by
  let k := i/16
  let j := i%16
  unfold span at u ⊢
  have b : k<n*n := by unfold k;omega
  have r := pulledPacket h b (aligned h a (by omega))
  have w := parsed x (fun m => (f (16*m)).core) l (by
    intro m o
    dsimp only
    rw [(pulledPacket h o (aligned h a (by omega))).1]
    rfl)
  by_cases q : j=15
  · have y : i=16*k+15 := by unfold k j at *;omega
    rw [y,r.2.1]
    by_cases m : k+1=n*n
    · change (f (16*(n*n))).core=_ at w
      rw [←m,r.1] at w
      change unpack _ _ = _ at w
      rw [w]
      simp [accepts,m,show 16*k+15+1=16*(n*n) by omega]
    simp [m,show 16*k+15+1≠16*(n*n) by omega]
  have z : i=16*k+j := by unfold k j;omega
  rw [z,r.2.2 j (by unfold j at *;omega)]
  simp [show 16*k+j+1≠16*(n*n) by unfold j at *;omega]

end Rule30.TrackFlag.Slate

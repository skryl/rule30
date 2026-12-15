import Rule30.Quad.GliderThresholdRace

/-! Check every possible starting tick for the signal in an ordinary
finite light cone. Only the displayed stationary site is inspected. -/
namespace Rule30.Quad.Glider.Threshold
open Packet Ruler Plan.Packed

private def samples (a p : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => join 1 1 (a >>> p) (samples (update 1 a) (p-1) d)

private theorem sample (a p d i : Nat) (h : i<d) :
    (samples a p d).testBit i=(evolve a i).testBit (p-i) := by
  induction d generalizing a p i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      have z := join_left (L:=1) (x:=a >>> p) (y:=samples (update 1 a) (p-1) d)
        (j:=0) (n:=1) (i:=0) (by decide) (by decide)
      simpa [Plan.Packed.bit,samples,evolve,Nat.testBit_shiftRight] using z
    | succ i =>
      have z := join_right (L:=1) (x:=a >>> p) (y:=samples (update 1 a) (p-1) d)
        (j:=0) (n:=1) (i:=i+1) (by omega)
      simpa [Plan.Packed.bit,samples,evolve,ih _ _ _ (by omega : i<d),
        show p-1-i=p-(i+1) by omega] using z

private def positions (d w : Nat) : Nat → Nat
  | 0 => ones d
  | i+1 =>
    let m := w >>> i
    positions d w i &&& (if (2292:Nat).testBit i then m else m ^^^ ones d)

private theorem kept {k d w n : Nat} (e : k<d)
    (h : ∀ i<n,w.testBit (i+k)=(2292:Nat).testBit i) :
    (positions d w n).testBit k=true := by
  induction n with
  | zero => simp [positions,e]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    rw [positions,Nat.testBit_and,a]
    have z := h n (by omega)
    cases g : (2292:Nat).testBit n <;> simp [g] at z ⊢ <;>
      simp [Nat.testBit_shiftRight,Nat.testBit_xor,z,e]

def rejects (n a p d : Nat) :=
  decide (d+11≤p ∧ p+d+12≤n) && positions d (samples a p (d+12)) 13 == 0

theorem cone {x : Row} {j : Int} {t s a n p d : Nat}
    (h : Has (frame x t) j n a) (site : j+↑p+↑t= -54)
    (cert : rejects n a p d=true) (lo : t≤s) (hi : s<t+d) :
    ¬signal x s := by
  rw [rejects,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
  intro f
  have z : (positions d (samples a p (d+12)) 13).testBit (s-t)=true := by
    apply kept (by omega)
    intro i li
    let k := i+(s-t)
    have q := after h k (m:=p-k+1) (by unfold k;omega) (p-k) (by omega)
    rw [←add,frame,show t+k=s+i by unfold k;omega,
      show j+↑(p-k:Nat)+↑(s+i:Nat)= -54 by unfold k;omega] at q
    rw [sample _ _ _ _ (by omega)]
    exact q.trans (f ⟨i,li⟩)
  rw [cert.2] at z
  simp at z

end Rule30.Quad.Glider.Threshold

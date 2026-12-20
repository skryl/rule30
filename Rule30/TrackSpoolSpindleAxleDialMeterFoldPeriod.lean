import Rule30.TrackSpoolSpindleAxleDialMeterFoldDrive

/-!
A common arrival date modulo a Western block's period. Every additional
ray can at worst double the period because Rule 30 is left-permutive.
The proof works up to a finite, unknown arrival, without requiring
the eastern input to be periodic after that arrival.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive
open Ruler (frame)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6900

def Window (x y : Row) (r : Int) (N : Nat) :=
  ∀i,r-↑N≤i → i<r → x i=y i

variable {x y : Row} {j i : Int} {n t P : Nat} {v : Bool}

theorem xorReturn (h : ∀k,k<t → frame x (k+P) (i+1)=frame x k (i+1) ∧
    frame x (k+P) (i+2)=frame x k (i+2)) :
    (frame x (t+P) i ^^ frame x t i)=(frame x P i ^^ x i) := by
  induction t with
  | zero => rw [Nat.zero_add,Ruler.origin]
  | succ t ih =>
    have a := h t (Nat.lt_succ_self _)
    rw [show t+1+P=t+P+1 by omega,HiddenTile.advance,HiddenTile.advance,a.1,a.2,
      ←ih (fun _ _=>h _ (by omega)),localRule,localRule]
    generalize frame x (t+P) i=u
    generalize frame x t i=w
    generalize (frame x t (i+1) || frame x t (i+2))=b
    cases b <;> cases u <;> cases w <;> rfl

theorem At.period (h : At x j n v) (N : Nat)
    (r : j-144-↑N≤i) (s : i<j-142) (l : t+96*2^N<poll n) :
    frame x (t+96*2^N) i=frame x t i := by
  induction N generalizing t i with
  | zero =>
    let a := (i-(j-144)).toNat
    have u := (h.drive l a (by unfold a;omega)).symm
    have w := h.drive (k:=t) (by omega) a (by unfold a;omega)
    rw [show j-144+↑a=i by unfold a;omega,clock,show (t+96*2^0)%96=t%96 by omega] at u
    rw [show j-144+↑a=i by unfold a;omega,clock] at w
    exact u.trans w
  | succ N ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at l ⊢
    let P := 96*2^N
    by_cases z : j-144-↑N≤i
    · rw [←Nat.add_assoc,ih z s (by omega),ih z s (by omega)]
    have a : ∀k,k<t+P → frame x (k+P) (i+1)=frame x k (i+1) ∧
        frame x (k+P) (i+2)=frame x k (i+2) := by
      intro k g
      exact ⟨ih (by omega) (by omega) (by unfold P at g;omega),
        ih (by omega) (by omega) (by unfold P at g;omega)⟩
    have q := (xorReturn a).trans (xorReturn (t:=t) (fun r u=>a r (by omega))).symm
    rw [←Nat.add_assoc]
    exact (show ∀u w b : Bool,(u ^^ w)=(w ^^ b) → u=b by decide) _ _ _ q

theorem At.block (h : At x j n v) (N d : Nat) (c : n=2^N*d) :
    Window (frame x (poll n)) (frame x 102) (j-144) N := by
  -- One tick short of the sample, both driving rays still have their
  -- prescribed values. This suffices even for the last return.
  have g (i : Int) (r : j-144-↑N≤i) (s : i<j-142) :
      frame x (101+96*2^N*d) i=frame x 101 i := by
    suffices a : ∀k,k≤d → frame x (101+96*2^N*k) i=frame x 101 i from a d (Nat.le_refl _)
    intro k l
    induction k with
    | zero => simp
    | succ k ih =>
      have q := Nat.mul_le_mul_left (96*2^N) l
      rw [Nat.mul_succ (96*2^N) k] at q
      have f : 96*2^N*d=96*n := by rw [c,Nat.mul_assoc]
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (h.period N r s (by unfold poll;omega)).trans (ih (by omega))
  intro i r s
  rw [show poll n=101+96*2^N*d+1 by rw [poll,c,Nat.mul_assoc];omega,
    show 102=101+1 by decide,HiddenTile.advance,HiddenTile.advance,g i r (by omega),
    g (i+1) (by omega) (by omega),g (i+2) (by omega) (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive

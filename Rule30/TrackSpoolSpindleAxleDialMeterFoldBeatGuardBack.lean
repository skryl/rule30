import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardFar

/-!
A prescribed right pair and a known last strip determine all previous
strips. Two 14-bit exclusions suffice where the detector straddles an
interface. The certificates inspect just one half at each time.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve agree)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800

def next (N u c : Nat) := evolve (Plan.Packed.join 1 N u c) 1 % (2^N)
def history (N : Nat) (c : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | r+1 => next N (history N c s r) (c r)
def differs (w d e : Nat) := (w >>> d) % (2^14) ≠ (Probe.marker >>> e) % (2^14)

variable {x : Row} {j i : Int} {n u v a d e t k s : Nat} {c : Nat → Nat}

theorem mismatch (h : Has x j n u) (b : d+14≤n) (l : e+14≤28)
    (q : j+↑d=i+↑e) (z : differs u d e) : Quiet x i := by
  intro g
  apply z
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases m : k<14
  · rw [h _ (by omega),g _ (by omega),show j+↑(d+k:Nat)=i+↑(e+k:Nat) by omega]
  simp [m]

theorem recover (h : Has (frame x 1) j n (next n u v)) (l : Has x (j+↑n) 2 v) :
    Has x j n u := by
  let z := Plan.Packed.join 1 n u v
  let y : Row := fun a=>z.testBit (a-j).toNat
  have full : Has y j (n+2) z := by
    intro a r
    rw [show y (j+↑a)=z.testBit (j+↑a-j).toNat by rfl,show (j+↑a-j).toNat=a by omega]
  have base := (Has.split (n:=n) (m:=2) full)
  have f := Dial.advance (b:=n) full 1 (by omega)
  have same (a : Int) (r : j≤a) (q : a<j+↑n) : frame x 1 a=frame y 1 a := by
    have e := h (a-j).toNat (by omega)
    rw [next,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
        f _ (by omega),show j+↑(a-j).toNat=a by omega] at e
    exact e.symm
  have eq (k : Nat) (a : Int) (l0 : j≤a) (lo : j+↑n-↑k≤a) (hi : a<j+↑n+2) :
      x a=y a := by
    induction k generalizing a with
    | zero =>
      have z := (l (a-(j+↑n)).toNat (by omega)).symm.trans (base.2 _ (by omega))
      rwa [show j+↑n+↑(a-(j+↑n)).toNat=a by omega] at z
    | succ k ih =>
      by_cases m : j+↑n≤a
      · exact ih _ l0 (by omega) hi
      have p := same a l0 (by omega)
      rw [HiddenTile.advance,HiddenTile.advance,Ruler.origin,Ruler.origin,localRule,localRule,
        ih (a+1) (by omega) (by omega) (by omega),ih (a+2) (by omega) (by omega) (by omega)] at p
      exact (by decide : ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b) _ _ _ p
  intro k r
  rw [base.1 k r]
  exact (eq n _ (by omega) (by omega) (by omega)).symm

theorem back (w : Has (frame x t) j n (history n c s t))
    (h : ∀r,r<t → Has (frame x r) (j+↑n) 2 (c r)) (l : k≤t) :
    Has (frame x k) j n (history n c s k) := by
  induction t with
  | zero => rwa [show k=0 by omega]
  | succ t ih =>
    by_cases r : k=t+1
    · rw [r];exact w
    rw [Ruler.add,history] at w
    exact ih (recover w (h _ (by omega))) (fun _ g=>h _ (by omega)) (by omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard

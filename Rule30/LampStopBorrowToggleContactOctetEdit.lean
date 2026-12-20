import Rule30.LampStopBorrowToggleContactOctetRun

/-!
A later update is determined by the actual five raw cells and the
unchanged eastern half-line. The proof compares with a second seed
only to certify the orbit from this local condition.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100

variable {x y z : Row} {j : Int} {b d v : Bool} {q : Data} {n k r i : Nat}

theorem Timing.later (h : Timing x j n v) (l : i≤n) :
    Timing (frame x (12288*i)) j (n-i) v := by
  constructor
  · intro t e
    rw [←Ruler.add]
    have a := h.drive (12288*i+t) (by omega)
    rw [clock,show (6+(12288*i+t))%96=(6+t)%96 by omega] at a
    exact a
  intro k e
  rw [←Ruler.add,←Nat.mul_add,show decide (k=n-i)=decide (i+k=n) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega]
  exact h.phase _ (by omega)

theorem Timing.also (h : Timing x j n v) (u : ∀r,j-192≤r → y r=x r) :
    Timing y j n v := by
  constructor
  · intro t l r w
    rw [Ruler.same u _ _ (by omega)]
    exact h.drive t l r w
  intro t l r w
  rw [Ruler.same u _ _ (by omega)]
  exact h.phase t l r w

private def patch (x : Row) (j : Int) (b d : Bool) (q : Data) : Row := fun r =>
  if r<j-192 then (code b d q).testBit (r-(j-197)).toNat else x r

private theorem upperBits : ∀b d : Bool,∀q : Data, ∀i : Fin 53, 5≤i.val →
    (code b d q).testBit i.val=(code false false 0).testBit i.val := by
  decide +kernel

private theorem patchFits (p : Has x (j-197) 53 (code b d q)) (a c : Bool) (s : Data) :
    Has (patch x j a c s) (j-197) 53 (code a c s) := by
  intro i l
  rw [patch]
  split
  · rw [show (j-197+↑i-(j-197)).toNat=i by omega]
  rw [←p i l]
  exact (upperBits a c s ⟨i,l⟩ (by change 5≤i;omega)).trans (upperBits b d q ⟨i,l⟩ (by change 5≤i;omega)).symm

theorem Timing.resume (h : Timing x j n v) (p : Has x (j-197) 53 (code b d q))
    (l : 0<n) (u : ∀r,j-192≤r → y r=frame x 42 r) {a c : Bool} {s : Data}
    (w : Has y (j-197) 5 (output a c s)) (e : k≤n) :
    Has (frame y (12288*k)) (j-197) 5
      (output (Stride.output a (decide (k=n)) v) c (runReg a c s k)) := by
  have east : ∀r,j-192≤r → patch x j a c s r=x r := by
    intro r t
    rw [patch,if_neg (by omega)]
  have claim := fun {k} => (h.also east).shows (k:=k) (patchFits p a c s)
  have first := claim (k:=0) (Nat.zero_le n)
  simp only [Nat.mul_zero,Nat.add_zero,decide_eq_false (by omega : 0≠n),Stride.output,
    Bool.false_and,Bool.xor_false,runReg] at first
  have same : ∀r,j-197≤r → y r=frame (patch x j a c s) 42 r := by
    intro r z
    by_cases f : j-192≤r
    · exact (u r f).trans (Ruler.same east _ _ f).symm
    let i := (r-(j-197)).toNat
    have e : j-197+↑i=r := by unfold i;omega
    have m : i<5 := by unfold i;omega
    have a := (w i m).symm.trans (first i m)
    rw [e] at a
    exact a
  intro i z
  rw [Ruler.same same _ _ (by omega),←Ruler.add]
  exact claim e i z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet

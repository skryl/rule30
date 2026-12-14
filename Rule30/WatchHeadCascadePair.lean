import Rule30.WatchHeadCascadeDecode

/-!
A first address changes one of the amounts. The very same two
physical sites set the next signal through a NOR. This signal
and the two lengths yield the address at the second writer.
-/
namespace Rule30.HeadCascade
open HeadCompare (writeX change replace)

structure Opened (v : Row) (o : Int) (u d : Nat) (x k r : Bool) : Prop where
  gate : Gate v (right o u-11) x r
  meter : Meter (run v 11) o u d k

structure Updated (v : Row) (o : Int) (u d : Nat) (x y k : Bool) : Prop where
  write : Written v (right o u-1) x y
  meter : Meter (step v) o u d k

variable {v : Row} {o : Int} {u d : Nat} {x y k r : Bool}

theorem Opened.update (h : Opened v o u d x k r) :
    Updated (run v 10) o u d (writeX x r) r k := by
  have p := h.gate.write
  rw [show right o u-11+10=right o u-1 by omega] at p
  exact ⟨p,h.meter⟩

theorem Updated.encoded (h : Updated v o u d x y k) :
    Encoded v o u d x y k 1 := by
  have b := h.write.beacon
  rw [Int.sub_add_cancel] at b
  exact ⟨h.write.fields,h.meter,b⟩

theorem Opened.encoded (h : Opened v o u d x k r) :
    Encoded v o u d x false k 11 :=
  ⟨h.gate.read.1,h.meter,h.update.encoded.beacon⟩

theorem Opened.switch (h : Opened v o u d x k r) (p : Bool) :
    Opened (change v (right o u-11) p) o u d x k p :=
  ⟨h.gate.switch p,h.meter.not_changed (fun i hi => h.gate.same p i (by omega))⟩

theorem Updated.patch (h : Updated v o u d x y k) (a b : Bool) :
    Updated (replace v (right o u-1) a b) o u d a b k :=
  ⟨h.write.patch a b,h.meter.not_changed (fun i hi => h.write.below a b i (by omega))⟩

theorem Updated.pulse (h : Updated v o u d x y k) : step v (right o u)=nor x y := by
  simpa using h.write.emit

theorem Updated.again (h : Updated v o u d x y k) :
    Gate (run v (1+flight true d)) (o-17) k (equal u d x y) := by
  rw [run_add]
  exact h.meter.decision h.pulse

theorem Updated.written (h : Updated v o u d x y k) :
    Written (run v (1+flight true d+10)) (o-7)
      (writeX k (equal u d x y)) (equal u d x y) := by
  have a := h.again.write
  rwa [←run_add,show o-17+10=o-7 by omega] at a

theorem Opened.again (h : Opened v o u d x k r) :
    Gate (run v (11+flight true d)) (o-17) k (equal u d (writeX x r) r) := by
  rw [run_add]
  exact h.meter.decision h.update.pulse

theorem Opened.written (h : Opened v o u d x k r) :
    let q := equal u d (writeX x r) r
    Written (run v (11+flight true d+10)) (o-7) (writeX k q) q := by
  have a := h.again.write
  rwa [←run_add,show o-17+10=o-7 by omega] at a

theorem Opened.amounts (h : Opened v o u d x k r) (w : Nat)
    (enough : flight true u+3≤w) :
    let original := observe v o w 11
    let final := observe (run v 10) o w 1
    (if r then final.1=original.1 ∧ final.2+1=original.2
     else final.2=original.2 ∧
       (if x then final.1+1=original.1 else final.1=original.1+1)) ∧
    Gate (run v (11+flight true d)) (o-17) k (decide (final.1=final.2)) := by
  dsimp only
  rw [h.encoded.decode w enough,h.update.encoded.decode w enough]
  exact ⟨adjustment u d x r,h.again⟩

end Rule30.HeadCascade

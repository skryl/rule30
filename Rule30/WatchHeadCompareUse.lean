import Rule30.WatchHeadCompareGate

/-!
The single collision cell suffices to redirect the write. The
subsequent reader also receives some neighboring cells, so it is
proved here on the ordinary path and under edits of the stored data.
-/
namespace Rule30.HeadCompare
open Packet (Has evolve agree)

variable {v : Row} {j : Int} {a : Nat} {x y z r e : Bool}

def change (v : Row) (j : Int) (p : Bool) := HeadSplit.put v (j+17) (!p)

def redirect (w : Nat) (p : Bool) :=
  (w ^^^ (w &&& 131072)) ||| (131072 * (!p).toNat)

set_option maxHeartbeats 2000000 in
theorem Offered.redirect (h : Offered v j x y z r e) (p : Bool) :
    Fields (run (change v j p) 10) (j+10) (writeX x p) (writeY y p) z := by
  have k : ∀ x y z r e p : Bool, ∀ i : Fin 30,
      (HeadCompare.redirect (offer x y z r e) p).testBit i.val =
        (if i.val=17 then !p else (offer x y z r e).testBit i.val) := by decide +kernel
  have q : Has (change v j p) j 30 (HeadCompare.redirect (offer x y z r e) p) := by
    intro i hi
    rw [k x y z r e p ⟨i,hi⟩,change,HeadSplit.put]
    simp only [show j+↑i=j+17 ↔ i=17 by omega,h i hi]
  have t : ∀ x y z r e p : Bool,
      let w := evolve (HeadCompare.redirect (offer x y z r e) p) 10
      w.testBit 1=writeX x p ∧ w.testBit 2=writeY y p ∧ w.testBit 0=z := by
    decide +kernel
  have u := q.after 10 (m:=3) (by decide)
  obtain ⟨i,b,c⟩ := t x y z r e p
  have w := u 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at w
  exact ⟨(u 1 (by decide)).symm.trans i,(u 2 (by decide)).symm.trans b,w.symm.trans c⟩

theorem Path.write (h : Path v j a x y z r e) :
    Saved (run v (ticks a+10)) (j+↑(ticks a)+10) (writeX x r) (writeY y r) z r e := by
  rw [run_add]
  exact h.arrival.write

theorem Path.result (h : Path v j a x y z r e) (g : (r || e)=r) :
    run v (ticks a+14) (j+↑(ticks a)+14)=(z ^^ select x y r) := by
  rw [run_add]
  exact h.arrival.answer g

theorem Path.meeting (h : Path v j a x y z r e) :
    let k := j+↑(ticks a)
    let w := run v (ticks a)
    Fields w k x y z ∧ w (k+17)=(!r) ∧
    ∀ p, Fields (run (change w k p) 10) (k+10) (writeX x p) (writeY y p) z :=
  ⟨h.arrival.load.1,h.arrival.load.2,h.arrival.redirect⟩

theorem Path.consumed (h : Path v j a x y z r e) :
    let k := j+↑(ticks a)+10
    let w := run v (ticks a+10)
    Fields w k (writeX x r) (writeY y r) z ∧ w (k+4)=(r || e) ∧
    run w 4 (k+4)=read (writeX x r) (writeY y r) z (r || e) ∧
    ∀ p q, run (replace w k p q) 4 (k+4)=read p q z (r || e) :=
  ⟨h.write.values.1,h.write.values.2,h.write.use,h.write.test⟩

end Rule30.HeadCompare

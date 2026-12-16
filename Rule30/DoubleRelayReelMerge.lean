import Rule30.DoubleRelayReel

/-!
The exposed ninth bit cannot be recovered at the high data pin of the
ordinary *next* station by using any fixed western continuation.
This obstruction only concerns the original speed and pin.
-/
namespace Rule30.DoubleRelay.Reel
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

variable {x y : Row} {i : Int} {n v t k w : Nat} {s a b : Bool}

theorem common (p : Has x i n v) (q : Has y i n v) (j : Int) (l : i≤j) (u : j<i+n) :
    x j=y j := by
  have h : (j-i).toNat<n := by omega
  have g := (p _ h).symm.trans (q _ h)
  rwa [show i+↑(j-i).toNat=j by omega] at g

/-- A path is checked for the stated duration as well as its output. -/
def cert (n v t k w : Nat) (ds : String) :=
  (Stride.elapsed (Stride.parse ds)==t) && Stride.checkSteps w k n v (Stride.parse ds)

theorem certified {ds : String} (h : Has x i n v) (p : cert n v t k w ds=true) :
    Has (run x t) (i+t) k w := by
  rw [cert,Bool.and_eq_true,beq_iff_eq] at p
  rw [← p.1]
  exact Stride.sound h p.2

private theorem test (s a : Bool) (r : Fin 32) :
    cert 36 (join 1 31 (join 1 24 (scan s).bits (field a true true)) r.val)
      19 5 (if s then 12 else 13) "3133333"=true := by
  decide +revert +kernel

theorem merged (h : (scan s).Present x) (d : cell x a true true) :
    Has (run x 19) (-5) 5 (if s then 12 else 13) := by
  rw [Present,show (scan s).width=24 from rfl] at h
  obtain ⟨r,p⟩ := more (h.append d) 5
  exact certified p (test _ _ r)

/-- The entire west through site −1 agrees at tick 19, with no assumption
on either eastern tail. -/
theorem merge (h : (scan s).Present x) (u : LeftEq x y)
    (p : cell x a true true) (q : cell y b true true) :
    LeftEq (run x 19) (run y 19) := by
  have h' := h.other u.symm
  have low : ∀ j : Int, j≤ -2 → run x 15 j=run y 15 j := by
    intro j hj
    by_cases l : -9≤j
    · exact common (scanned h p) (scanned h' q) j l (by omega)
    · have e := shield (scanSafe s) h u (j+9) (by omega)
      change run x 15 (j+9+(15:Nat)-(24:Nat))=run y 15 (j+9+(15:Nat)-(24:Nat)) at e
      rwa [show j+9+(15:Nat)-(24:Nat)=j by omega] at e
  intro j hj
  by_cases l : -5≤j
  · exact common (merged h p) (merged h' q) j l (by omega)
  · rw [show 19=15+4 from rfl,run_add,run_add]
    exact light_cone (fun i _ hi => low i (by omega))

theorem blocked (h : (scan s).Present x) (u : LeftEq x y)
    (p : cell x a true true) (q : cell y b true true) (n : Nat) (j : Int) (l : j+n<0) :
    run x (19+n) j=run y (19+n) j := by
  rw [run_add,run_add]
  exact light_cone (fun i _ hi => merge h u p q i (by omega))

/-- On these two inputs the ordinary scanner emits opposite Rule 110
bits. The high pin of its next ordinary successor is identical. -/
theorem noNextHigh (h : (scan s).Present x) (u : LeftEq x y)
    (p : cell x false true true) (q : cell y true true true) :
    run x 11 (-1)≠run y 11 (-1) ∧ run x 30 (-12)=run y 30 (-12) := by
  refine ⟨?_,blocked h u p q 11 (-12) (by decide)⟩
  rw [emitted h p,emitted (h.other u.symm) q]
  decide

end Rule30.DoubleRelay.Reel

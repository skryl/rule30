import Rule30.TwoSixValveRotorRun

/-!
The first zero-exit wire at tick six is an essential local
input to the second test. On a halting input, flipping only
that site suppresses the entire infinite alarm trace. The
converse edit on a nonhalting trajectory starts the pulse train.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Native (Suffix)
open Packet (evolve)

def flip (u : Row) (i : Nat) : Row := fun j => if j=i then !u j else u j

variable {u : Row} {v : Nat}

theorem one (u : Row) (i : Nat) (j : Int) : flip u i j≠u j ↔ j=i := by
  unfold flip
  split <;> simp_all

theorem changed (h : Suffix u 0 v) (i : Nat) :
    Suffix (flip u i) 0 (v ^^^ 2^i) := by
  intro j
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h,flip]
  by_cases e : i=j
  · subst j;simp
  simp [e,show (j:Int)≠i by omega]

theorem Held.target (h : Held u true false) :
    frame u 6 (pc 6 2)=false ∧ frame u 7 (pc 7 4)=true ∧
    frame (flip (frame u 6) (pc 6 2)) 1 (pc 7 4)=false := by
  refine ⟨h.first.2.2,h.second,?_⟩
  change localRule (frame u 6 0) (frame u 6 1) (!(frame u 6 2))=false
  rw [h.first.1,h.first.2.1,h.first.2.2]
  rfl

private theorem high (h : Suffix u 0 v) {x y : Bool} {s : Nat}
    (e : v=evolve (code x y) s) (t : Nat) :
    detector.fires (frame u t) ↔ x=true ∧ y=false ∧ (s+t)%64=7 := by
  let r := seed x y (fun _ => false)
  have g := placed x y (fun _ => false)
  have f : ∀ j≥0, u j=frame r s j := by
    intro j l
    have q := h j.toNat
    rw [e,g.after] at q
    simpa only [r,Int.zero_add,Int.toNat_of_nonneg l] using q.symm
  rw [←g.alarm (s+t),Ruler.add]
  unfold Detector.fires
  exact forall_congr' (fun j => by rw [Ruler.same f t _ (by unfold detector;simp)])

theorem Held.silenced (h : Held u true false) (t : Nat) :
    ¬detector.fires (frame (flip (frame u 6) (pc 6 2)) t) := by
  rw [high (changed (Suffix.after h 6) (pc 6 2))
    (x:=true) (y:=true) (s:=46) (by decide +kernel)]
  simp

theorem Held.enabled (h : Held u true true) (t : Nat) :
    detector.fires (frame (flip (frame u 46) (pc 6 2)) t) ↔ t%64=1 := by
  rw [high (changed (Suffix.after h 46) (pc 6 2))
    (x:=true) (y:=false) (s:=6) (by decide +kernel)]
  simp only [true_and];omega

theorem Held.delayed (h : Held u false false) (t : Nat) :
    detector.fires (frame (flip (frame u 6) (pc 6 1)) t) ↔ t%64=39 := by
  rw [high (changed (Suffix.after h 6) (pc 6 1))
    (x:=true) (y:=false) (s:=32) (by decide +kernel)]
  simp only [true_and];omega

end Rule30.Two.Six.Valve.Rotor

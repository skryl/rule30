import Rule30.TrackSpoolSpindleAxleDialMeterUse

/-!
One fixed ten-site patch identifies the first use of the signed
register. Eight possible words distinguish all four input residues
and both trits. No earlier occurrence is possible during any wait,
even on individual ticks between twelve-tick seams.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (chunk)
set_option maxHeartbeats 3300000
set_option maxRecDepth 9500

def label : Fin 4 → Bool → Nat
  | 0,false => 0x3cd
  | 0,true => 0x068
  | 1,false => 0x36d
  | 1,true => 0x096
  | 2,false => 0x3b1
  | 2,true => 0x03b
  | 3,false => 0x316
  | 3,true => 0x0d5

def Stamp (x : Row) (j : Int) (z : Fin 4) (b : Bool) := Has x (j-36) 10 (label z b)
def Quiet (x : Row) (j : Int) (t : Nat) :=
  ∀i,i<t → ∀z b,¬Stamp (frame x i) j z b
def First (x : Row) (j : Int) (t : Nat) (z : Fin 4) (b : Bool) :=
  Quiet x j t ∧ Stamp (frame x t) j z b

def snap (z : Fin 4) (b : Bool) (t : Nat) :=
  let a := chunk 64 (seed z b) (t/3)
  evolve a.2 (t%3)

theorem idle : ∀z : Fin 4,∀t : Fin 12,∀d b,
    agree 10 (evolve (pad z) t.val >>> 12) (label d b)=false := by decide +kernel

theorem fits : ∀z b,∀t : Fin 28,
    22+2*(t.val%3)≤(chunk 64 (seed z b) (t.val/3)).1 := by decide +kernel

theorem working : ∀z b,∀t : Fin 27,∀d c,
    agree 10 (snap z b t.val >>> 12) (label d c)=false := by decide +kernel

theorem final : ∀z b,agree 10 (snap z b 27 >>> 12) (label z b)=true := by decide +kernel

variable {x y : Row} {j : Int} {k n a t : Nat} {z d : Fin 4} {b c : Bool}

theorem part (h : Has x (j-48) 22 a) : Has x (j-36) 10 (a >>> 12) := by
  intro i e
  rw [Nat.testBit_shiftRight,h _ (by omega),show j-48+↑(12+i:Nat)=j-36+↑i by omega]

theorem equal {r s : Nat} (h : Has x j 10 r) (g : Has x j 10 s) : agree 10 r s=true := by
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<10
  · simp [Nat.testBit_and,l,h i l,g i l]
  simp [Nat.testBit_and,l]

theorem unique (h : Stamp x j z b) (g : Stamp x j d c) : z=d ∧ b=c := by
  have v : ∀z b d c,agree 10 (label z b) (label d c)=true → z=d ∧ b=c := by decide +kernel
  exact v _ _ _ _ (equal h g)

theorem wait (h : Head x j z) (e : Border x j) : Quiet x j 12 := by
  intro i l d b v
  have u := part (Dial.advance (b:=22) (h.padReady e) i (by omega))
  exact Bool.false_ne_true ((idle z ⟨i,l⟩ d b).symm.trans (equal u v))

theorem active (h : Head x j z) (e : Border x j)
    (r : Has x j 16 (trit.state (Ruler.pulse (!b)))) : First x j 27 z b := by
  have y : Has x (j-48) 64 (seed z b) :=
    (h.padReady e).append (by rw [show j-48+↑(48:Nat)=j by omega];exact r)
  have u (i : Nat) (l : i<28) : Has (frame x i) (j-36) 10 (snap z b i >>> 12) := by
    have a : 22+2*(i%3)≤(chunk 64 (seed z b) (i/3)).1 := fits z b ⟨i,l⟩
    have f := part (Dial.advance (b:=22) (clip y (i/3) (by omega)) (i%3) a)
    rw [←Ruler.add,show 3*(i/3)+i%3=i by omega] at f
    exact f
  refine ⟨?_,(u 27 (by decide)).replace (Nat.le_refl _) (final _ _)⟩
  intro i l d c v
  exact Bool.false_ne_true ((working z b ⟨i,l⟩ d c).symm.trans (equal (u i (by omega)) v))

theorem prior (h : Head x j (digit a)) (g : Clock x j n) : Quiet x j (12*n) := by
  intro i l d b
  have c := h.elapsed (n:=i/12) (fun k u => g k (by omega))
  have v := wait c (g _ (by omega)) (i%12) (by omega) d b
  rwa [←Ruler.add,show 12*(i/12)+i%12=i by omega] at v

theorem combine (h : Quiet x j t) (g : First (frame x t) j k z b) : First x j (t+k) z b := by
  refine ⟨?_,by rw [Ruler.add];exact g.2⟩
  intro i l d c
  by_cases a : i<t
  · exact h i a d c
  have u := g.1 (i-t) (by omega) d c
  rwa [←Ruler.add,show t+(i-t)=i by omega] at u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter

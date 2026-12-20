import Rule30.HiddenFollowRecord

/-!
A second layout computes the address from two data inputs. The
request pin, both operands, and the two candidate entries can be
varied independently. A generated address occupies a single raw
cell before either of the entry sites used below.
-/
namespace Rule30.HiddenFollow.Computed
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def pack (q x y b c : Bool) : Nat :=
  0x8c61c423187108c61c423187108c61c423187108c61c578a87108c61c56 ^^^
  (q.toNat <<< 107) ^^^ (x.toNat * 0x15bb000000000000000000000000) ^^^
  (y.toNat <<< 92) ^^^ (b.toNat * 0x56ec0000) ^^^ (c.toNat * 0x748000000000)

def line (t : Nat) : Nat :=
  (0x18d8d99966363666598d8d99966363666598d8d9996636 >>> (2*t)) % 4

def check : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, p, s => decide (p%4=line s) && check n (tick p) (s+1)

theorem sound {n p s : Nat} (h : check n p s=true) (t : Nat) (l : t<n) :
    play p t % 4=line (s+t) := by
  induction n generalizing t p s with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [← commute,show s+(t+1)=s+1+t by omega]
      exact ih h.2 _ (by omega)

def Stored (z : Row) (j : Int) (q x y b c : Bool) := Strip z j 239 (pack q x y b c)

theorem boundary : ∀ q x y b c, check 91 (pack q x y b c) 0=true := by decide +kernel

theorem cells : ∀ q x y b c,
    let p := pack q x y b c
    p.testBit 107=q ∧ p.testBit 92=y ∧
    (play p 3).testBit 108=x ∧
    (play p 39).testBit 66=(q && (x && y)) ∧
    (play p 41).testBit 46=c ∧
    (play p 50).testBit 51=(q && (x && y)) ∧
    (play p 54).testBit 30=b ∧
    (play p 91).testBit 0=(q && select (x && y) b c) := by decide +kernel

variable {z : Row} {j : Int} {q x y b c : Bool}

theorem Stored.pair (h : Stored z j q x y b c) (t : Nat) (l : t<91) :
    Strip (frame z t) j 2 (line t) := by
  have v := sound (boundary q x y b c) t l
  rw [Nat.zero_add] at v
  exact (evolve h t).trim (by omega) v

theorem Stored.history (h : Stored z j q x y b c) :
    z (j+107)=q ∧ z (j+92)=y ∧ run z 3 (j+111)=x ∧
    run z 39 (j+105)=(q && (x && y)) ∧ run z 41 (j+87)=c ∧
    run z 50 (j+101)=(q && (x && y)) ∧ run z 54 (j+84)=b ∧
    run z 91 (j+91)=(q && select (x && y) b c) := by
  obtain ⟨u,v,w,d,e,f,g,o⟩ := cells q x y b c
  refine ⟨(h 107 (by decide)).trans u,(h 92 (by decide)).trans v,?_,?_,?_,?_,?_,?_⟩
  · simpa [frame,Int.add_assoc] using ((evolve h 3) 108 (by decide)).trans w
  · simpa [frame,Int.add_assoc] using ((evolve h 39) 66 (by decide)).trans d
  · simpa [frame,Int.add_assoc] using ((evolve h 41) 46 (by decide)).trans e
  · simpa [frame,Int.add_assoc] using ((evolve h 50) 51 (by decide)).trans f
  · simpa [frame,Int.add_assoc] using ((evolve h 54) 30 (by decide)).trans g
  · simpa [frame] using ((evolve h 91) 0 (by decide)).trans o

theorem Stored.read (h : Stored z j true x y b c) :
    run z 39 (j+105)=(run z 3 (j+111) && z (j+92)) ∧
    run z 50 (j+101)=run z 39 (j+105) ∧
    run z 91 (j+91)=(if run z 50 (j+101) then run z 41 (j+87) else run z 54 (j+84)) := by
  obtain ⟨_,v,w,d,e,f,g,o⟩ := h.history
  rw [w,v,d,e,f,g,o]
  simp [select]

end Rule30.HiddenFollow.Computed

import Rule30.CouplerDualSplice

/-! To generate the next physical trace language, append two free
digits to an allowed trace and apply the ternary rule. At width four
a single rule application already produces exactly that language. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

variable {s v : Tape}

def Prefix (s v : Tape) (n : Nat) := ∀t<n,s t=v t

def Image (s : Tape) (n k : Nat) := ∃v,Prefix (layers v k) s n

theorem Possible.ofRow (h : Prints x a s n) : Possible s n := by
  intro b
  refine ⟨Stripe.offset x (a-b),?_⟩
  intro t l
  rw [←h t l,trace,trace,Stripe.offsetRun,Stripe.offset,Stripe.offset,
    show b+(a-b)=a by omega,show b+1+(a-b)=a+1 by omega]

theorem Possible.ofPrefix (h : Possible s n) (e : Prefix s v n) : Possible v n := by
  intro a
  obtain ⟨x,g⟩ := h a
  exact ⟨x,fun t l => (g t l).trans (e t l)⟩

theorem Possible.image (h : Possible s n) (k : Nat) : Image s n k := by
  obtain ⟨x,f⟩ := h 0
  exact ⟨trace x (0+↑k),by rw [natural];exact f⟩

theorem oneStep (s : Tape) (n : Nat) :
    Possible s (n+1) ↔ ∃v,Possible v n ∧ Prefix (pass v) s (n+1) := by
  constructor
  · intro h
    obtain ⟨x,f⟩ := h 0
    exact ⟨trace x (0+1),Possible.ofRow (x:=x) (a:=0+1) (fun _ _ => rfl),
      by rw [western];exact f⟩
  rintro ⟨v,h,g⟩
  exact (grow h).ofPrefix g

def patch4 (a b c d : Digit) : Row :=
  let k := ((a.val*3+b.val)*3+c.val)*3+d.val
  let table := 0x80010041404303020000000023222100202444250005040727060000000000000000000000000015141600171272130000007010117f3f3e001e1f1d7d1c000000000d0c0e000f4909080038390b4b0a
  fun i => Nat.testBit table (8*k+(i+3).toNat)

set_option maxHeartbeats 9000000 in
private theorem four : ∀a b c d e : Digit,
    let x := patch4 (combine a b) (combine b c) (combine c d) (combine d e)
    trace x 0 0=combine a b ∧ trace x 0 1=combine b c ∧
      trace x 0 2=combine c d ∧ trace x 0 3=combine d e := by decide +kernel

theorem widthFour (s : Tape) : Possible (pass s) 4 := by
  have h := four (s 0) (s 1) (s 2) (s 3) (s 4)
  let x := patch4 (pass s 0) (pass s 1) (pass s 2) (pass s 3)
  apply Possible.ofRow (x:=x) (a:=0)
  intro t l
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem allWidths (s : Tape) (n : Nat) : Possible (layers s (n+1)) (n+4) := by
  induction n with
  | zero => exact widthFour _
  | succ n ih => exact grow ih

theorem stabilizes (s : Tape) (n : Nat) :
    Possible s (n+4) ↔ Image s (n+4) (n+1) := by
  constructor
  · exact fun h => h.image _
  rintro ⟨v,h⟩
  exact (allWidths v n).ofPrefix h

theorem eventual (s : Tape) (n : Nat) :
    (∀k,Image s (n+4) k) ↔ Image s (n+4) (n+1) :=
  ⟨fun h => h _,fun h => ((stabilizes s n).mpr h).image⟩

end Rule30.Coupler.Wicket.Dual

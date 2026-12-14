import Rule30.WatchHeadRatesEdit

/-!
The ordinary update, its response to the newly written upper bit
and the effect of a single change to the hand at installation.
-/
namespace Rule30.HeadRates
open HeadSplit (put)
open Ruler (frame)

namespace State
variable (s : State) (p : List Bool) (n : Nat)

theorem measured (r : Nat) (h : radius s p n≤r) :
    let a := HeadRates.decode (s.row p n) r
    let b := HeadRates.decode (run (s.row p n) 736) (r+736)
    a=s.visit n ∧ b=a.next ∧
    (if a.hand then b.a 2=a.a 2 ∧ b.a 3=a.a 3+1
     else b.a 2=a.a 2+1 ∧ b.a 3=a.a 3) ∧
    (if a.bits.pick then b.a 0=a.a 0+1 ∧ b.a 1=a.a 1
     else b.a 0=a.a 0 ∧ b.a 1=a.a 1+1) := by
  have u : radius s p (n+1)≤r+736 := by unfold radius tick at *;omega
  dsimp only
  rw [s.parsed p n r h,s.advance,s.parsed _ _ _ u,visit]
  exact ⟨rfl,rfl,(s.visit n).choice⟩

theorem fresh :
    let b := (s.visit (n+1)).bits
    let i := previous b
    let old := s.row p n (i+↑(tick n))
    let new := s.row p (n+1) (i+↑(tick (n+1)))
    new=(!old) ∧ (if b.s then new=b.q else new=b.r) := by
  have f (k : Nat) :
      s.row p k (-24+↑(tick k))=(s.visit k).bits.q ∧
      s.row p k (-23+↑(tick k))=(s.visit k).bits.r := by
    have a := s.fields p k
    rw [show -24+↑(tick k)=(tick k:Int)-24 by omega,
      show -23+↑(tick k)=(tick k:Int)-23 by omega,←a]
    exact ⟨rfl,rfl⟩
  dsimp only
  have a := f n
  have b := f (n+1)
  rw [visit,update] at b ⊢
  cases h : (s.visit n).bits.s <;> simp [previous,Bits.next,h] at b ⊢ <;>
    simp [b.1,b.2,a.1,a.2]

theorem active :
    let b := (s.visit (n+1)).bits
    let j := (tick (n+1):Int)
    let v := s.row p (n+1)
    let w := change v j b
    let t := if b.s then 736 else 1472
    let a := raw (run v t) (j+↑t)
    let c := raw (run w t) (j+↑t)
    c.x=(!a.x) ∧ c.y=(!a.y) := by
  have h : Port (shift (s.row p (n+1)) (tick (n+1))) (tape s.a p) (s.visit (n+1)).bits :=
    s.port p (n+1)
  have g := responsive h
  dsimp only at g ⊢
  cases e : (s.visit (n+1)).bits.s <;> simp only [e,Bool.false_eq_true,if_false,if_true] at g ⊢
  · exact g.2.2.2.2
  exact ⟨g.1,g.2.1⟩

def turn := {s with hand:=!s.hand}

theorem single :
    seed s.turn p=put (seed s p) (-22) (!(seed s p (-22))) := by
  have table : ∀ x y q r h : Bool, ∀ i : Fin 26,
      (Bits.mk x y q r (!h)).word.testBit i.val =
      if i.val=4 then !((Bits.mk x y q r h).word.testBit 4)
      else (Bits.mk x y q r h).word.testBit i.val := by decide +kernel
  funext j
  rw [put]
  by_cases a : j< -26
  · rw [if_neg (by omega),seed,seed,if_pos a,if_pos a]
  by_cases b : j<0
  · have u := table s.bits.x s.bits.y s.bits.q s.bits.r s.hand
      ⟨(j+26).toNat,by omega⟩
    simp only [show (j+26).toNat=4 ↔ j= -22 by omega] at u
    rw [seed,seed,seed,if_neg a,if_pos b,if_neg a,if_pos b,
      if_neg (show ¬(-22:Int)< -26 by decide),if_pos (show (-22:Int)<0 by decide)]
    exact u
  rw [if_neg (by omega),seed,seed,if_neg a,if_neg b,if_neg a,if_neg b]
  rfl

theorem reversed :
    s.turn.a=s.a ∧ s.turn.bits.mode=(!s.bits.mode) ∧
    (s.turn.visit (4*n)).a 0=s.a 0+s.bits.rate 1*n ∧
    (s.turn.visit (4*n)).a 1=s.a 1+s.bits.rate 0*n ∧
    (s.turn.visit (4*n)).a 2=(s.visit (4*n)).a 2 ∧
    (s.turn.visit (4*n)).a 3=(s.visit (4*n)).a 3 := by
  have a : s.turn.bits.mode=(!s.bits.mode) := by simp [turn,Bits.mode,bits]
  refine ⟨rfl,a,?_⟩
  simp [growth,Bits.rate,a,show s.turn.a=s.a from rfl]

end State
end Rule30.HeadRates

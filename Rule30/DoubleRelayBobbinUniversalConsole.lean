import Rule30.DoubleRelayBobbinUniversalDefs
import Rule30.DoubleRelayBobbinUniversalPrimes

/-! Positive interpreter paths. Arithmetic includes both exits of an
order. The save and restore loops leave the program intact. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

abbrev World := Quotient.State Stage

def Leap (a b : World) : Prop :=
  ∃ n, 0<n ∧ iterateSource (Quotient.next interpreter) a n = b

theorem Leap.trans {a b c : World} (h : Leap a b) (g : Leap b c) : Leap a c := by
  obtain ⟨i,p,u⟩ := h
  obtain ⟨j,q,v⟩ := g
  exact ⟨i+j, by omega, by rw [Quotient.compose, u, v]⟩

theorem accept {q r : Stage} {x y : Nat} (d a : Nat) (z : Stage) (n : Nat)
    (e : interpreter q = some ⟨d,a,r,z⟩)
    (l : x=(d+1)*n) (h : y=(a+1)*n) : Leap (q,x) (r,y) := by
  refine ⟨1,by decide,?_⟩
  subst x y
  simp [iterateSource, Quotient.next, e, Quotient.Order.eval, Quotient.Order.accept,
    Nat.mul_div_cancel_left]

theorem reject {q z : Stage} {x : Nat} (d a : Nat) (r : Stage)
    (e : interpreter q = some ⟨d,a,r,z⟩) (h : x%(d+1) ≠ 0) : Leap (q,x) (z,x) := by
  refine ⟨1,by decide,?_⟩
  simp [iterateSource, Quotient.next, e, Quotient.Order.eval, Quotient.Order.accept, h]

theorem duplicate (p x y i s t : Nat) :
    Leap (.copy,pack p x y i s t) (.restore,pack 0 x y i (s+p) (t+p)) := by
  induction p generalizing s t with
  | zero => exact reject 6 14 .copy rfl (by simp [testP])
  | succ p ih =>
    have a : Leap (.copy,pack (p+1) x y i s t) (.copy,pack p x y i (s+1) (t+1)) := by
      apply accept 6 14 .restore (pack p x y i s t) rfl (P _ _ _ _ _ _)
      rw [S,T]
      omega
    have h := a.trans (ih (s+1) (t+1))
    rwa [show s+1+p=s+(p+1) by omega, show t+1+p=t+(p+1) by omega] at h

theorem restore (p x y i s t : Nat) :
    Leap (.restore,pack p x y i s t) (.seek,pack (p+t) x y i s 0) := by
  induction t generalizing p with
  | zero => exact reject 4 6 .restore rfl (by simp [testT])
  | succ t ih =>
    have a : Leap (.restore,pack p x y i s (t+1)) (.restore,pack (p+1) x y i s t) :=
      accept 4 6 .seek (pack p x y i s t) rfl (T _ _ _ _ _ _) (P _ _ _ _ _ _)
    have h := a.trans (ih (p+1))
    rwa [show p+1+t=p+(t+1) by omega] at h

theorem reload (p x y i : Nat) :
    Leap (.copy,pack p x y i 0 0) (.seek,pack p x y i p 0) := by
  have h := duplicate p x y i 0 0
  rw [Nat.zero_add] at h
  have u := h.trans (restore 0 x y i p p)
  rwa [Nat.zero_add] at u

theorem clear (p x y i s : Nat) :
    Leap (.clear,pack p x y i s 0) (.copy,pack p x y i 0 0) := by
  induction s with
  | zero => exact reject 2 0 .clear rfl (by simp [testS])
  | succ s ih =>
    have a : Leap (.clear,pack p x y i (s+1) 0) (.clear,pack p x y i s 0) :=
      accept 2 0 .copy (pack p x y i s 0) rfl (S _ _ _ _ _ _) (Nat.one_mul _).symm
    exact a.trans ih

end Rule30.DoubleRelay.Bobbin.Universal

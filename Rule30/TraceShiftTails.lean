import Rule30.ClockRecurrencePeriod

/-!
A translated return on a half-row gives a uniform bound on its
spatial preperiod. Two such rows with the same distant western tail
must agree throughout the periodic part, even if the periods
initially supplied by the bound are different.
-/
namespace Rule30.TraceShift
open Diagonal.Packets.Spatial (Repeats)
open Ruler (frame)

def Together (x y : Row) := ∃ a, ∀ i≤a, x i=y i

variable {x y : Row} {a : Int} {b : Nat}

theorem Together.at_time (h : Together x y) (t : Nat) :
    Together (frame x t) (frame y t) := by
  obtain ⟨j,w⟩ := h
  refine ⟨j-2*↑t,fun i l => Diagonal.Packets.Spatial.cone ?_⟩
  intro k hk
  exact w _ (by omega)

theorem extend {p : Nat} (e : ∀ i≤a, x (i-p)=x i)
    (i : Int) (l : i≤a) (n : Nat) : x (i-↑(n*p:Nat))=x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Int.natCast_add,←Int.sub_sub,e _ (by omega),ih]

theorem Together.shared (h : Together x y) (g : Repeats x a b) (f : Repeats y a b)
    (i : Int) (l : i≤a-b) : x i=y i := by
  obtain ⟨j,w⟩ := h
  obtain ⟨s,p,hp,z,g⟩ := g
  obtain ⟨t,q,hq,u,f⟩ := f
  let m := (i-j).toNat
  have v : m ≤ (m*p)*q := Nat.le_trans (Nat.le_mul_of_pos_right m hp)
    (Nat.le_mul_of_pos_right _ hq)
  rw [←extend g i (by omega) (m*q),←extend f i (by omega) (m*p),
    show m*q*p=m*p*q by rw [Nat.mul_assoc,Nat.mul_comm q,←Nat.mul_assoc]]
  exact w _ (by unfold m at *;omega)

end Rule30.TraceShift

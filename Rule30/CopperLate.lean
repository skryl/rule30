import Rule30.CopperBack

/-! A sender prepared at a scheduled time. Receivers far enough
downstream are guaranteed to have kept ticking since initialization. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Repetition

def Before (x : Row) (d : Int) (T p : Nat) :=
  ∃ r, Lower x d r ∧ (r+T)%13=p%13 ∧ ∀ t<T, ¬hit (run x t) d

variable {x : Row} {d : Int} {T n : Nat}

theorem clean (h : Lower (run x T) d 4) (a : T<n) :
    Before x (d-41*↑n) T (4+n) := by
  induction T generalizing d n with
  | zero => exact ⟨_,Coupler.downstream h _,rfl,by omega⟩
  | succ T ih =>
    have q : Lower (run x T) (d-41) 4 := retreat h
    obtain ⟨p,e,k,z⟩ := ih (n:=n-1) q (by omega)
    rw [show d-41-41*↑(n-1:Nat)=d-41*↑n by omega] at e z
    refine ⟨p,e,by omega,?_⟩
    intro t ht
    rcases Nat.eq_or_lt_of_le (show t≤T by omega) with rfl|b
    · rw [show d-41*↑n=d-41-41*↑(n-2+1:Nat) by omega]
      exact q.far _
    exact z t b

theorem announce (h : Coupler.Panel (run x T) d)
    (u : Before x (d-41*↑n) T (4+n)) (a : run x T (d+31)=false) :
    First x (d-41*↑n) (T+(72+129*n)) ∧
    Broken (run x) (d-41*↑n) (T+(72+129*n)+1) := by
  obtain ⟨p,e,k,z⟩ := u
  obtain ⟨f,g⟩ := h.send a n
  have b : First x (d-41*↑n) (T+(72+129*n)) := by
    refine ⟨by rw [run_add];exact f.1,?_⟩
    intro t ht
    by_cases l : t<T
    · exact z t l
    rw [show t=T+(t-T) by omega,run_add]
    exact f.2 _ (by omega)
  refine ⟨b,Coupler.missing e b (by rw [run_add];exact g) (by omega) ?_⟩
  omega

theorem inTime (h : Coupler.Panel (run x T) d)
    (u : Before x (d-41*↑n) T (4+n)) :
    Failed (run x) (d-41*↑n) ↔ run x T (d+31)=false := by
  refine ⟨?_,fun a => (announce h u a).2.fails⟩
  intro f
  cases a : run x T (d+31) with
  | false => rfl
  | true =>
    obtain ⟨p,e,_,z⟩ := u
    have good (t : Nat) : ¬hit (run x t) (d-41*↑n) := by
      by_cases l : t<T
      · exact z t l
      rw [show t=T+(t-T) by omega,run_add]
      exact (h.block a).1 n _
    have ck (t : Nat) := (Coupler.rhythm e t (fun r _ => good r)).current
    obtain ⟨t,g⟩ := f
    exfalso
    apply g
    rw [ck,ck,clock,clock,show (p+(t+13))%13=(p+t)%13 by omega]

end Rule30.Copper

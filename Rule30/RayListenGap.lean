import Rule30.RayListenRotate

/-!
An even positive delay is forced. In any half-cycle there are an odd
number of pulses. If all successive pulse spacings were odd, the
boundary bit on pulse ticks would follow tick parity, contradicting
its complement at every even half-period.
-/
namespace Rule30.Listen
open Ruler (frame)

variable {x : Row} {j : Int} {t p n : Nat}

structure Spacing (x : Row) (j : Int) (t n : Nat) : Prop where
  pos : 0<n
  last : live x j (t+n)=true
  clear : ∀ d, 0<d → d<n → live x j (t+d)=false
  change : frame x (t+n) j= !frame x t j

theorem Visit.spacing (v : Visit x j t n) (on : live x j t=true) :
    Spacing x j t n := by
  have pos : 0<n := by
    by_cases m : n=0
    · obtain ⟨a,b⟩ := v.immediate.mp m
      simp [live,a,b] at on
    omega
  have high (d : Nat) (lo : 0<d) (hi : d≤n) : frame x (t+d) j=true := by
    rw [show t+d=t+1+(d-1) by omega];exact v.between _ (by omega)
  have endHigh := high n pos (Nat.le_refl _)
  refine ⟨pos,?_,?_,?_⟩
  · have a := v.next
    unfold Available at a
    rw [show t+1+n=t+n+1 by omega,pulse,endHigh] at a
    simpa using a
  · intro d lo hi
    have a := high (d+1) (by omega) (by omega)
    rw [← Nat.add_assoc,pulse,high d lo (by omega)] at a
    simpa using a
  · rw [endHigh,show frame x t j=false from v.low];rfl

namespace Clock
variable (h : Clock x j p)
include h

theorem live_again (t : Nat) : live x j (t+p)=live x j t := by
  rw [live,live,(h.shift t).2 _ (by omega),(h.shift t).2 _ (by omega)]

theorem pulse_by (t : Nat) : ∃ i<p, live x j (t+i)=true := by
  apply Classical.byContradiction
  intro no
  have frozen (d : Nat) (hi : d≤p) : frame x (t+d) j=frame x t j := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have f : live x j (t+d)=false :=
        Bool.eq_false_iff.mpr (fun e => no ⟨d,hi,e⟩)
      rw [← Nat.add_assoc,pulse,f,Bool.xor_false,ih (by omega)]
  have a := frozen p (Nat.le_refl _)
  rw [h.flip] at a
  simp at a

theorem next_spacing (on : live x j t=true) :
    ∃ s n, Visit x j s n ∧ live x j s=true ∧ Spacing x j t n := by
  cases e : frame x t j with
  | false =>
    have v := h.visit (t:=t) e
    exact ⟨t,_,v,on,v.spacing on⟩
  | true =>
    have a : Available x j (t+p) := by simp [Available,h.flip,e]
    have u : live x j (t+p)=true := (h.live_again _).trans on
    have q := (h.visit a).spacing u
    refine ⟨t+p,_,h.visit a,u,q.pos,?_,?_,?_⟩
    · rw [← h.live_again,Nat.add_right_comm]
      exact q.last
    · intro d lo hi
      rw [← h.live_again,Nat.add_right_comm]
      exact q.clear d lo hi
    · have f := q.change
      rw [Nat.add_right_comm,h.flip,h.flip] at f
      exact Bool.not_inj f

omit h in
private theorem follows (all : ∀ t, live x j t=true → ∃ n, Spacing x j t n ∧ n%2=1)
    (on : live x j t=true) (k : Nat) (stop : live x j (t+k)=true) :
    frame x (t+k) j=(frame x t j ^^ decide (k%2=1)) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    by_cases small : k=0
    · simp [small]
    obtain ⟨n,v,odd⟩ := all t on
    have pos := v.pos
    have fit : n≤k := by
      by_cases m : k<n
      · rw [v.clear k (by omega) m] at stop
        contradiction
      omega
    have e : t+n+(k-n)=t+k := by omega
    have z := ih (k-n) (by omega) v.last (by rw [e];exact stop)
    rw [e,v.change] at z
    rw [z]
    by_cases b : k%2=1
    · simp [b,show (k-n)%2=0 by omega]
    simp [b,show (k-n)%2=1 by omega]

theorem long : ∃ t n, Visit x j t n ∧ live x j t=true ∧
    0<n ∧ n%2=0 ∧ frame x t (j+1)=true ∧ frame x t (j+2)=true := by
  apply Classical.byContradiction
  intro no
  have all (t : Nat) (on : live x j t=true) : ∃ n, Spacing x j t n ∧ n%2=1 := by
    obtain ⟨s,n,v,u,z⟩ := h.next_spacing on
    refine ⟨n,z,?_⟩
    have pos := z.pos
    by_cases a : n%2=0
    · have b := falls u ((v.spacing u).clear 1 (by decide) (by omega))
      exact False.elim (no ⟨s,n,v,u,pos,a,b⟩)
    omega
  obtain ⟨q,_,v⟩:=h.pulse_by 0
  have f := follows all v p ((h.live_again _).trans v)
  rw [h.flip,h.even] at f
  simp at f

end Clock
end Rule30.Listen

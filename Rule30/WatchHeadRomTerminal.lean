import Rule30.WatchHeadRomPop

/-!
The terminal address is the unique initially nonclear band
whose first clearance lights the raw cell on ray 12.
There is no successive pop traversal or previous-symbol input.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)

def Terminal (x : Row) (k t : Nat) : Prop :=
  q.clear (5*k) x=false ∧ q.First x (q.clear (5*k)) t ∧ q.after x t 12=true

theorem terminal (d : Deck) (j : Nat) (w : Word) (h : w≠[]) :
    ∃ t,t<scale (j+w.length) ∧ Terminal (row d j w) (j+w.length) t := by
  have p : 0<w.length := by cases w <;> simp_all
  obtain ⟨t,a,f,r⟩ := jump d j w.length w p (Nat.le_refl _)
  refine ⟨t,a,?_,f,?_⟩
  · rw [Bool.eq_false_iff,Ne,row,clear]
    intro z
    have e := f.2.1
    rw [row,tick,clear] at e
    exact Nat.not_le_of_lt a (Nat.le_of_dvd f.1 ((Nat.dvd_add_iff_right z).mpr e))
  rw [r,List.drop_length,empty];rfl

theorem power (d : Deck) (k : Nat) : live d (scale k) 12=false := by
  have h := congrArg Prod.fst (visible d (scale k))
  rw [wrap] at h
  change live d (scale k) 12=(panel (scale (k%4)%15)).1 at h
  rw [h]
  have v : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases v with e|e|e|e <;> rw [e] <;> decide +kernel

theorem excess (j : Nat) (w : Word) (k : Nat) (h : j+w.length<k) :
    launch j w<scale k := by
  have z := (skip j w.length w (Nat.le_refl _)).2.1
  have l : scale (j+w.length+1)≤scale k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [grow] at l
  rw [List.drop_length] at z
  change launch j w≤scale (j+w.length)*15 at z
  have := positive (j+w.length)
  omega

theorem address {d : Deck} {j k t : Nat} {w : Word}
    (h : Terminal (row d j w) k t) : k=j+w.length := by
  obtain ⟨a,f,r⟩ := h
  by_cases lo : k≤j
  · rw [row,Bool.eq_false_iff,Ne,clear,launch,scale] at a
    exact False.elim (a (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _))
  by_cases hi : j+w.length<k
  · have z := excess j w k hi
    let u := scale k-launch j w
    have e : launch j w+u=scale k := by unfold u;omega
    have g : q.First (row d j w) (q.clear (5*k)) u :=
      clearance d (by omega) (by omega) (by rw [e];exact Nat.dvd_refl _)
    obtain rfl := q.firstUnique f g
    rw [row,tick,e,power] at r
    contradiction
  let n := k-j
  have b : j+n=k := by unfold n;omega
  obtain ⟨u,_,g,e⟩ := jump d j n w (by omega) (by omega)
  rw [b] at g e
  have z := q.firstUnique f g
  rw [z,e,empty] at r
  have v : w.length≤n := by simpa using r
  omega

end Rule30.HeadRom

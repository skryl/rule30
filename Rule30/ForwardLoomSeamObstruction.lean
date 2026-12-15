import Rule30.ForwardLoomSeamBarrier

/-! Two applications to arbitrarily late first missed beats.
A fixed clock strip to the east must break too. A compatible
outgoing transport strip cannot carry both versions of the run. -/
namespace Rule30.ForwardLoom.Strip
open Seam

variable {x : Row} {a : Int} {d n p c : Nat}

theorem wall (g : 0<d) (v : 0<p) (a₀ : 0≤a)
    {j : Nat} (f : Missing x j) (l : a+↑(2*j+1 : Nat)≤↑(n*d : Nat)) (u : p≤j) :
    ¬Stock x a d n p 0 := by
  intro h
  have e : 2*p+(2*(j-p)+1)=2*j+1 := by omega
  have t := h.back g (by omega) 2 (2*(j-p)+1) 0 (by omega) (by omega) (by omega)
  rw [e,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] at t
  have z := f.2 (j-p) (by omega)
  exact Bool.false_ne_true (f.1.symm.trans (t.trans z))

theorem mismatch {k j m l : Nat} (h : j≤m) :
    let x := run (seed (laterInput k m l)) (contact k j)
    let s := 40*(m-j)+36
    run x s 0=false ∧ run (changeOne x) s 0=true := by
  let w := laterInput k m l
  let t := contact k j
  let r := 10*k+20*m+30
  have z : 2*r+1=t+(40*(m-j)+36) := by unfold t r contact;omega
  have f : run (seed w) (2*r+1) 0=false := (later_mark k m l).2.2.1.1
  have b : edited (seed w) t (2*r+1) 0=true := sustained k j m l h r
  rw [z,run_add] at f
  rw [edited,if_neg (by omega),show 2*r+1-t=40*(m-j)+36 by omega] at b
  exact ⟨f,b⟩

theorem fails {k j m l : Nat} (h : j≤m)
    (g : 0<d) (v : 0<p) (a₀ : 0≤a)
    (floor : p≤40*(m-j)+36) (enough : a+↑(40*(m-j)+36:Nat)≤↑(n*d:Nat)) :
    let x := run (seed (laterInput k m l)) (contact k j)
    ¬(Stock x a d n p p ∧ Stock (changeOne x) a d n p p) := by
  dsimp only
  rintro ⟨r,t⟩
  obtain ⟨q,z⟩ := mismatch (k:=k) (l:=l) h
  have e := ballistic g v _ a₀ enough floor
    (by intro i f;rw [changeOne,if_neg (by omega)]) r t
  exact Bool.false_ne_true (q.symm.trans (e.trans z))

end Rule30.ForwardLoom.Strip

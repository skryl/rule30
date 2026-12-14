import Rule30.CompassRun

/-!
The incoming count survives even a reset as a delayed signal.
Every ten ticks its position relative to the original command
changes by exactly nine sites. It eventually performs an XOR
on the very ray where the command was read.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

variable {p : Program} {i c t : Nat} {x : Row} {b j : Int}

private theorem leading (h : Lane .right x t b) (j : Int) (lo : j<b+3) :
    x j=stock t j := by
  by_cases lt : j<b
  · exact h.early _ lt
  have a := h.1
  change (95+b+11*t)%101=90 at a
  have eq (k : Nat) (hk : k<3) : x (b+k)=stock t (b+k) := by
    rw [h.2.1.1 k (show k<Form.right.span by change k<5;omega),stock,
        bit.same (j:=90+k) (by omega)]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide
  have m := eq (j-b).toNat (by omega)
  rwa [show b+↑(j-b).toNat=j by omega] at m

private theorem marker (h : Lane .right x t b) :
    x (b+3)=false ∧ stock t (b+3)=true := by
  have a := h.1
  change (95+b+11*t)%101=90 at a
  rw [stock,bit.same (j:=93) (by omega)]
  exact ⟨(h.2.1.1 3 (by decide)).trans (by decide),by decide⟩

def ray (c k : Nat) : Int := 202*c-2-9*k

private theorem shadow (h : Record c x) (ne : c≠0) (k : Nat) :
    Lane .right (frame (full false x) (10*k)) (10*k) (ray c k-3) := by
  have a := h.noKick
  rw [form,gap,if_neg ne,if_neg ne] at a
  have q := (a.right k).1
  rw [Nat.zero_add,show (202:Int)*c-5-9*k=ray c k-3 by unfold ray;omega] at q
  exact q

theorem Active.retain (h : Active p i c x) (t : Nat) (j : Int) (lo : -1≤j) :
    frame x t j=(frame (full false x) t j ^^ (p i && decide (j= -1))) := by
  by_cases e : j= -1
  · subst j
    have u := Pulse.unique (x:=x) (y:=full false x) (j:= -1)
      (fun j hj => (if_neg (show ¬j<0 by omega)).symm) t
    have g : full false x (-1)=true := by
      rw [full,if_pos (by decide),Bool.false_and,Bool.xor_false]
      decide
    rw [h.command,g] at u
    cases h1 : frame x t (-1) <;> cases h2 : frame (full false x) t (-1) <;>
      cases h3 : p i <;> simp [h1,h2,h3] at u ⊢
  rw [decide_eq_false e,Bool.and_false,Bool.xor_false]
  exact Ruler.same (a:=0) (fun j hj => (if_neg (show ¬j<0 by omega)).symm) _ _ (by omega)

theorem Active.before (h : Active p i c x) (ne : c≠0) (k : Nat)
    (j : Int) (lo : -1≤j) (hi : j<ray c k) :
    frame x (10*k) j=(stock (10*k) j ^^ (p i && decide (j= -1))) := by
  rw [h.retain _ _ lo,leading (shadow h.1 ne k) _ (by omega)]

theorem Active.arrive (h : Active p i c x) (ne : c≠0) (k : Nat)
    (lo : -1≤ray c k) :
    frame x (10*k) (ray c k)=(p i && decide (ray c k= -1)) ∧ stock (10*k) (ray c k)=true := by
  have v := marker (shadow h.1 ne k)
  rw [Int.sub_add_cancel] at v
  rw [h.retain _ _ lo,v.1,v.2,Bool.false_xor]
  exact ⟨rfl,rfl⟩

def probe (q : Nat) := 202*q+67

theorem Active.probe (h : Active p i c x) (q : Nat) (lo : 9*q+3≤c) :
    let t := 10*Compass.probe q
    frame x t (-1)=p i ∧ frame x t 0=false ∧
    frame x t 1=decide (9*q+3<c) ∧
    frame x (t+1) (-1)=(p i ^^ decide (9*q+3<c)) := by
  have m := h.before (by omega) (Compass.probe q)
  have s (j : Int) : stock (10*Compass.probe q) j=bit (92+j) := by
    unfold stock Compass.probe
    apply bit.same
    omega
  have u := m (-1) (by decide) (by unfold ray Compass.probe;omega)
  have v := m 0 (by decide) (by unfold ray Compass.probe;omega)
  rw [s,show bit (92+ -1)=false by decide,Bool.false_xor,decide_eq_true rfl,Bool.and_true] at u
  rw [s,show bit (92+0)=false by decide,decide_eq_false (by decide : (0:Int)≠ -1),
      Bool.and_false,Bool.xor_false] at v
  have w : frame x (10*Compass.probe q) 1=decide (9*q+3<c) := by
    by_cases e : 9*q+3=c
    · have a := (h.arrive (by omega) (Compass.probe q) (by unfold ray Compass.probe;omega)).1
      rw [show ray c (Compass.probe q)=1 by unfold ray Compass.probe;omega,
        decide_eq_false (by decide : (1:Int)≠ -1),Bool.and_false] at a
      rw [a,decide_eq_false (by omega)]
    rw [m 1 (by decide) (by unfold ray Compass.probe;omega),s,
      show bit (92+1)=true by decide,decide_eq_false (by decide : (1:Int)≠ -1),
      Bool.and_false,Bool.xor_false,decide_eq_true (by omega)]
  refine ⟨u,v,w,?_⟩
  rw [add,tick,u,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,v,w,Bool.false_or]

end Rule30.Rotor.Front.Pair.Compass

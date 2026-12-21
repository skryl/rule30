import Rule30.BobbinLogicReturnCyclerTwinReport

/-! An exact returning family can move the register cut on every
pass. The length of the descendant prefix is monotone in the cut
position. On the finite set of admissible cuts it has a fixed point. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (act below rep)
set_option Elab.async false

theorem finiteFixed {P : Nat → Prop} {f : Nat → Nat} {i b : Nat}
    (start : P i) (step : ∀i,P i → P (f i)) (bounded : ∀i,P i → i≤b)
    (mono : ∀i j,i≤j → f i≤f j) :
    ∃j,P j ∧ f j=j := by
  have first (i : Nat) : P i → ∃j,P j ∧ j≤f j := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro p
      by_cases d : i≤f i
      · exact ⟨i,p,d⟩
      · exact ih (f i) (by omega) (step i p)
  have last (n j : Nat) (p : P j) (h : j≤f j) (l : b≤j+n) : ∃j,P j ∧ f j=j := by
    have t := bounded (f j) (step j p)
    induction n generalizing j with
    | zero => exact ⟨j,p,by omega⟩
    | succ n ih =>
      by_cases e : f j=j
      · exact ⟨j,p,e⟩
      · exact ih (f j) (step j p) (mono _ _ h) (by omega) (bounded _ (step _ (step j p)))
  obtain ⟨j,h,d⟩ := first i start
  exact last b j h d (by omega)

namespace Cut

def Places (w : Nat → Tape) (a u b : Tape) := ∀n,w n=a++rep u n++b
def admits (w : Nat → Tape) (i : Nat) :=
  ∃a u b : Tape, a.length=i ∧ Places w a u b
def after (s w : Tape) (i : Nat) := (below (w.take i) s).length

variable {w z : Nat → Tape} {a u b s t : Tape} {k i : Nat}

theorem afterMono (s w : Tape) (i j : Nat) (h : i≤j) : after s w i≤after s w j := by
  have g := List.take_append_drop i (w.take j)
  rw [List.take_take,Nat.min_eq_left h] at g
  unfold after
  have e := congrArg (fun v => (below v s).length) g
  dsimp only at e
  rw [Action.below.product,List.length_append] at e
  omega

theorem Places.base (a0 : Places w a u b) : w 0=a++b := by
  rw [a0 0,rep,List.append_nil]

theorem Places.cut (a0 : Places w a u b) (s : Tape) :
    after s (w 0) a.length=(below a s).length := by
  rw [after,a0.base,List.take_left]

theorem Places.quiet (a0 : Places w a u b) (r : ∀n,act (w (k*n)) s=t) :
    act (rep u k) (act a s)=act a s := by
  have h (n : Nat) : act (a++rep (rep u k) n++b) s=t := by
    rw [←rep.mul,←a0 _,r]
  exact Duo.quiet (h 0) (h 1)

theorem Places.next (a0 : Places w a u b) (r : ∀n,act (w (k*n)) s=t)
    (e : ∀n,below (w (k*n)) s=z n) :
    Places z (below a s) (below (rep u k) (act a s)) (below b (act a s)) := by
  intro n
  rw [←e,a0 _,rep.mul]
  exact (separate (a0.quiet r) b n).2

theorem fixed (a0 : Places w a u b) (r : ∀n,act (w (k*n)) s=t)
    (e : ∀n,below (w (k*n)) s=w n) :
    ∃c v d : Tape, Places w c v d ∧ (below c s).length=c.length := by
  have start : admits w a.length := ⟨a,u,b,rfl,a0⟩
  have step (i : Nat) : admits w i → admits w (after s (w 0) i) := by
    rintro ⟨c,v,d,rfl,h⟩
    exact ⟨_,_,_,(h.cut s).symm,h.next r e⟩
  have l (i : Nat) : admits w i → i≤(w 0).length := by
    rintro ⟨c,v,d,rfl,h⟩
    rw [h.base,List.length_append]
    omega
  obtain ⟨_,⟨c,v,d,rfl,h⟩,j⟩ := finiteFixed start step l (afterMono s (w 0))
  exact ⟨c,v,d,h,(h.cut s).symm.trans j⟩

theorem Places.unique {c v d : Tape} (a0 : Places w a u b)
    (h : Places w c v d) (l : a.length=c.length) :
    a=c ∧ u=v ∧ b=d := by
  have q := a0.base.symm.trans h.base
  have x := List.append_inj_left q l
  have y := List.append_inj_right q l
  have r := (a0 1).symm.trans (h 1)
  simp only [x,y,rep,List.append_nil] at r
  exact ⟨x,List.append_cancel_left (List.append_cancel_right r),y⟩

end Cut
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo

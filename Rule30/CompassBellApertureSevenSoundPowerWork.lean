import Rule30.CompassBellApertureSevenSoundPowerHistory

/-! At a false appointment the machine has already entered
the permanent cycling regime. The command spanning that tick
consumes a generated one and appends A again. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open SparseTag (Bits)

def Work (s : State) (t : Nat) := ∃j p n,p%4=1 ∧ j+4*(n+1)=t ∧
    step s j=cfg p (group (n+1))

namespace Work
variable {s : State} {t : Nat}

theorem shift (h : Work s t) (d : Nat) : Work s (t+4*d) := by
  induction d with
  | zero => rw [Nat.mul_zero,Nat.add_zero];exact h
  | succ d ih =>
    obtain ⟨j,p,n,u,e,r⟩ := ih
    exact ⟨j+4,p+4,n,by omega,by omega,by rw [add,r,repeatBlock p n u]⟩

theorem later (h : Work s t) {u : Nat} (l : t≤u) (r : u%4=t%4) : Work s u := by
  rw [show u=t+4*((u-t)/4) by omega]
  exact h.shift _

theorem lead {y : State} {i : Nat} (h : Work y t) (l : step s i=y) : Work s (i+t) := by
  obtain ⟨j,p,n,u,e,r⟩ := h
  exact ⟨i+j,p,n,u,by omega,by rw [add,l,r]⟩

theorem oddCase (k d : Nat) (g : 2*k+3<2^d) :
    Work (active (2*k+3)) (commands d) := by
  have r : step (active (2*k+3)) (4*(2*k+3)+8)=middle (k+1) := by
    rw [show 2*k+3=2*(k+1)+1 by omega]
    exact odd (k+1)
  have u := (rescue k)
  let j := 4*(2*k+3)+8+(4*(k+1)+1)
  have w : Work (active (2*k+3)) (j+4*(k/2+1)) := by
    refine ⟨j,if k%2=0 then 1 else 5,k/2,by split <;> decide,rfl,?_⟩
    rw [show j=4*(2*k+3)+8+(4*(k+1)+1) from rfl,add,r,u]
  exact w.later (by unfold commands j;omega) (by unfold commands j;omega)

theorem existsAt (d k : Nat) (p : 0<k) (l : k<2^d) (a : ¬Power k) :
    Work (active k) (commands d) := by
  induction d generalizing k with
  | zero => rw [Nat.pow_zero] at l;omega
  | succ d ih =>
    have h : k≠1 := fun e => a ⟨0,e⟩
    obtain g|g : k=2*(k/2) ∨ k=2*(k/2-1)+3 := by omega
    · rw [Nat.pow_succ] at l
      have u := ih (k/2) (by omega) (by omega)
        (by rintro ⟨b,hb⟩;exact a ⟨b+1,by rw [Nat.pow_succ,←hb];omega⟩)
      have r := u.lead (even (k/2))
      rw [g]
      apply r.later <;> unfold commands <;> rw [Nat.pow_succ] <;> omega
    rw [g]
    exact oddCase _ _ (by omega)

end Work

theorem worker (w : Bits) (h : ¬Power (number w)) :
    ∃j p n,p%4=1 ∧ j+4*(n+1)=trial w ∧ source w j=cfg p (group (n+1)) := by
  have e : number w<top (bracket w) :=
    Nat.lt_of_le_of_ne (brackets w).2 (fun y => h ((choose w).mpr y))
  exact (Work.existsAt (bracket w+1) (number w) (by have := range w;omega) e h).lead (loading w)

theorem again (p n : Nat) (l : p%4=1) :
    CTS.next (cfg p (group (n+1)))=cfg (p+1) ((group (n+1)).tail++A) := by
  obtain h|h : p%8=1 ∨ p%8=5 := by omega
  · rw [same (q:=1) h,same (p:=p+1) (q:=2) (by omega)]
    rfl
  rw [same (q:=5) h,same (p:=p+1) (q:=6) (by omega)]
  rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Population

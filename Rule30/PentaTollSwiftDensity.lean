import Rule30.PentaTollSwiftLineQueue
import Rule30.PentaTollEyeLag

/-! Zero density in every sufficiently late window, uniformly in
its start. A window of width 9^d+1 meets at most 9^(d-1)+1 parent
slots even if both end points cut through a return block. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Eye (record merge capacity)
set_option Elab.async false
variable {α : Type} {c : Code α} {w : List α} {u v : Nat → Bool}

theorem subwindow (a : Nat → α) (u : Nat → Bool) {j n i m : Nat}
    (l : j≤i) (h : i+m≤j+n) : (record a u i m).length≤(record a u j n).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show d+m≤n by omega)
  rw [e,merge,merge,List.length_append,List.length_append]
  omega

theorem fanout (a b : Nat → α) (active : ∀k,v k=true → u (k/3)=true) (j n : Nat) :
    (record b v (3*j) (3*n)).length≤3*(record a u j n).length := by
  induction n with
  | zero => rw [Nat.mul_zero];exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ,merge,merge a u j n 1,List.length_append,List.length_append,←Nat.mul_add]
    by_cases h : u (j+n)=true
    · have z : record a u (j+n) 1=[a (j+n)] := by
        rw [record,Pitch.slide,Eye.names,if_pos h];rfl
      rw [z,List.length_singleton]
      have := capacity b v (3*(j+n)) 3
      omega
    have z := blank b v (3*(j+n)) 3 (by
      intro i l
      apply Bool.eq_false_iff.mpr
      intro e
      exact h (by simpa only [show (3*(j+n)+i)/3=j+n by omega] using active _ e))
    rw [z,List.length_nil]
    omega

def Thin (c : Code α) (u v : Nat → Bool) : Prop :=
  ∀d : Nat,∃t,∀j,t≤j →
    (record c.address u j (9^d+1)).length≤2*3^d ∧
    (record c.target v (3*j) (3*(9^d+1))).length≤6*3^d

theorem thinOfCuts {n t : Nat}
    (cuts : ∀k,3*t≤k → record c.address u 0 (n+3*k)=w++record c.target v 0 k)
    (active : ∀k,v k=true → u (k/3)=true) : c.Thin u v := by
  have spread (j m : Nat) (b : t≤j) :
      record c.address u (n+9*j) (9*m)=record c.target v (3*j) (3*m) := by
    have e := cuts (3*j+3*m) (by omega)
    rw [Nat.mul_add,←Nat.add_assoc,merge,Nat.zero_add,cuts _ (by omega),
      merge c.target _ 0 (3*j) (3*m),Nat.zero_add,←List.append_assoc] at e
    rw [show n+9*j=n+3*(3*j) by omega,show 9*m=3*(3*m) by omega]
    exact List.append_cancel_left e
  have bound (d : Nat) : ∃s,∀j,s≤j → (record c.address u j (9^d+1)).length≤2*3^d := by
    induction d with
    | zero => exact ⟨0,fun j _ => capacity _ _ j 2⟩
    | succ d ih =>
      obtain ⟨s,h⟩ := ih
      refine ⟨n+9*(s+t),?_⟩
      intro j l
      let i := (j-n)/9
      have a := h i (by unfold i;omega)
      rw [Nat.pow_succ,Nat.pow_succ]
      apply Nat.le_trans (subwindow c.address u (j:=n+9*i) (n:=9*(9^d+1))
        (by unfold i;omega) (by unfold i;omega))
      rw [spread _ _ (by unfold i;omega)]
      have := fanout c.address c.target active i (9^d+1)
      omega
  intro d
  obtain ⟨s,h⟩ := bound d
  refine ⟨s,fun j l => ⟨h j l,?_⟩⟩
  have := fanout c.address c.target active j (9^d+1)
  have := h j l
  omega

theorem Line.thin (p : c.Line w u v) (active : ∀k,v k=true → u (k/3)=true) :
    c.Thin u v := by
  apply thinOfCuts (n:=c.period) (t:=c.period*w.length) (w:=w) _ active
  intro k b
  simpa only [Nat.max_eq_right b] using p.fifo active k

theorem Pipe.thin (p : c.Pipe w u v) (ne : w≠[]) (active : ∀k,v k=true → u (k/3)=true) :
    c.Thin u v :=
  thinOfCuts (n:=c.period*w.length) (t:=0) (w:=w) (fun k _ => p.fifo ne active k) active

end Rule30.Penta.Toll.Swift.Nine.Code

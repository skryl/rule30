import Rule30.FrontLaunch

/-!
The checked 390-step sequence closes on itself after a translation
of 486 cells in the frame moving right. It controls an entire
half-line at every intermediate tick.
-/
namespace Rule30.Rotor.Front
open Ruler

variable {x y : Row} {j : Int} {r : Nat}

theorem move (x : Row) (d : Int) (t : Nat) :
    frame (shift x d) t=shift (frame x t) d := by
  funext i;exact shift_frame _ _ _ _

theorem Guard.shifted (u : Guard init x (j-486)) :
    Guard init (shift x (-486)) j := by
  obtain ⟨i,h,e⟩ := u
  refine ⟨i,h,fun k hk => ?_⟩
  rw [shift,show j+↑k+ -486=j-486+k by omega,e _ hk]

theorem Live.next (h : Live y) : Live (shift (frame y 390) (-486)) := by
  have a : Bond init (frame base 390) (frame y 390) (-2417-486) :=
    (cycle (-4750) _ _ initial h).1
  refine ⟨?_,legal.2.1,a.2.2.shifted⟩
  intro j l
  exact (returns _ l).trans (a.1 _ (by omega))

theorem Live.forever (h : Live y) (n : Nat) :
    Live (shift (frame y (390*n)) (-486*n)) := by
  induction n with
  | zero => simpa [origin,show shift y 0=y by funext j;simp [shift]] using h
  | succ n ih =>
    have q := ih.next
    rw [move,← add,← Nat.mul_succ] at q
    have a (x : Row) : shift (shift x (-486*n)) (-486)=shift x (-486*↑(n+1:Nat)) := by
      funext j;unfold shift;congr 1;omega
    rw [a] at q;exact q

theorem Live.corridor (h : Live y) (n : Nat) (lt : r<390)
    (far : j< -4750+↑(line r)) :
    frame y (390*n+r) (j-486*n)=frame base r j := by
  obtain ⟨_,z⟩ := cycle (-4750) _ _ initial (h.forever n)
  have q := z r lt j (by simpa only [Nat.zero_add] using far)
  rw [move,shift,← add,show j+ -486*↑n=j-486*↑n by omega] at q
  exact q.symm

theorem ground_step (j : Int) : frame ground 390 (j-486)=ground j := by
  rw [show 390=195*2 by rfl,shifts,ground,pattern,pattern,
    show (j-486+15*↑(2:Nat))%19=j%19 by omega]

theorem reference (n t : Nat) (j : Int) :
    frame ground (t+390*n) (j-486*n)=frame ground t j := by
  induction n generalizing t j with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show t+(390*n+390)=390+(t+390*n) by omega,
      add,show j-486*↑(n+1:Nat)=j-486*n+ -486 by omega,← shift_frame]
    have eq : (fun k => frame ground 390 (k+ -486))=ground := by
      funext k;exact ground_step _
    rw [eq,ih]

theorem phase19 (t : Nat) (j : Int) : frame ground t (j+19)=frame ground t j := by
  rw [ground,iterate_ring,pattern,pattern,show (j+19)%19=j%19 by omega]

end Rule30.Rotor.Front

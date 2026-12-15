import Rule30.DoubleRelayReuseInfinite

/-! A single intervention in absolute coordinates changes every
later digit, bank value (at positive widths) and recaptured packet. -/
namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Ruler Routing.Op

variable {w : Widths} {x : Row} {n : Nat}

theorem Cut.early (k : Cut) : k.date≤42 := by cases k <;> decide

theorem Ready.switch (a : Ready w n x) (k : Cut) :
    let y := Guarded.after (k.changed x) (239+13*w n-k.date) (285+22*w n)
    Paid (w n) (k.exit x) ∧ k.exit x 0=x 0 ∧ Ready w (n+1) y ∧ y 0=x 0 := by
  have l := a.supply
  unfold circuit at l
  obtain ⟨u,v,t⟩ := Cut.switch l a.2 k
  have eq : k.exit x 0=x 0 := v.trans (by cases x 0 <;> rfl)
  obtain ⟨p,h,e,g⟩ := pay (k.exit x) (k:=w n) u t
  have z : Guarded.after (k.changed x) (42-k.date) 0=k.exit x := by
    funext j;simp [Guarded.after,Rotor.Front.shift,Cut.exit]
  dsimp only
  rw [show 239+13*w n-k.date=42-k.date+(197+13*w n) by have := k.early;omega,
    show 285+22*w n=0+(285+22*w n) by omega,←Guarded.after_after,z,alignedLoop]
  exact ⟨p,eq,⟨h,g⟩,e.trans eq⟩

/-- The edit acts on the unshifted physical row. -/
def altered (w : Widths) (c : Bool) (n : Nat) (k : Cut) :=
  Recurrent.toggle (run (seed w c) (time w n+k.date)) (site w n+k.relative)

def replay (w : Widths) (c : Bool) (n : Nat) (k : Cut) (i : Nat) : Row := fun j =>
  run (altered w c n k) (time w (n+1+i)-(time w n+k.date)) (j+site w (n+1+i))

theorem localEdit (w : Widths) (c : Bool) (n : Nat) (k : Cut) :
    altered w c n k=fun j => k.changed (pass w c n) (j-(site w n+↑k.date-68)) := by
  have e : pass w c n=fun i => run (seed w c) (time w n) (i-(-site w n)) := by
    funext i;rw [physical];congr 1;omega
  funext j
  rw [Cut.placement,e,altered,Recurrent.toggle,Recurrent.toggle,Recurrent.translate,run_add,
    show j-(site w n+↑k.date-68)+↑k.date-68-(-site w n)=j by omega]
  split <;> split <;> first | rfl | omega

theorem initialEdit (w : Widths) (c : Bool) (n : Nat) (k : Cut) :
    replay w c n k 0=Guarded.after (k.changed (pass w c n))
      (239+13*w n-k.date) (285+22*w n) := by
  funext j
  have := k.early
  rw [replay,localEdit,Recurrent.translate,Guarded.after,Rotor.Front.shift,frame,Nat.add_zero,
    site,site,timeNext,spanNext]
  congr 1 <;> omega

theorem replayNext (w : Widths) (c : Bool) (n : Nat) (k : Cut) (i : Nat) :
    replay w c n k (i+1)=advance (w (n+1+i)) (replay w c n k i) := by
  have h : time w n+k.date≤time w (n+1+i) := by
    induction i with
    | zero => rw [Nat.add_zero,timeNext];have := k.early;omega
    | succ i ih => rw [←Nat.add_assoc,timeNext];omega
  have e : replay w c n k i=fun j => run (altered w c n k)
      (time w (n+1+i)-(time w n+k.date)) (j-(-site w (n+1+i))) := by
    funext j;rw [replay];congr 1;omega
  funext j
  rw [e,advance,Guarded.after,Rotor.Front.shift,frame,Recurrent.translate,←run_add,replay,
    ←Nat.add_assoc,timeNext,site,site,timeNext,spanNext]
  congr 1 <;> omega

theorem persistent (w : Widths) (c : Bool) (n : Nat) (k : Cut) (i : Nat) :
    let m := n+1+i
    let x := pass w c m
    let y := replay w c n k i
    Ready w m y ∧ y 0=(!x 0) := by
  dsimp only
  induction i with
  | zero =>
    rw [Nat.add_zero,initialEdit,next,(active w c n).next.2.2,Bool.not_not]
    exact ((active w c n).switch k).2.2
  | succ i ih =>
    rw [replayNext,←Nat.add_assoc,next]
    obtain ⟨a,b⟩ := ih.1.next.2
    rw [b,ih.2,(active w c (n+1+i)).next.2.2]
    exact ⟨a,rfl⟩

theorem opposite (w : Widths) (c : Bool) (n : Nat) (k : Cut) (i : Nat) :
    let m := n+1+i
    let x := pass w c m
    let y := replay w c n k i
    incoming y=outgoing x ∧ outgoing y=incoming x ∧
    total (w m) x+total (w m) y=2^(w m)-1 ∧
    Packet.Has (Recurrent.frame (front (observe x) (w m)) 5) 0 8
      (packet (Receiver.result (!x 0))) ∧
    Packet.Has (Recurrent.frame (front (observe y) (w m)) 5) 0 8
      (packet (Receiver.result (x 0))) := by
  obtain ⟨a,e⟩ := persistent w c n k i
  have r := (active w c (n+1+i)).next.1
  have s := a.next.1
  have v := r.2.2.2.2.2.2.1
  have t := s.2.2.2.2.2.2.1
  rw [r.2.1] at v
  rw [s.2.1,e,Bool.not_not] at t
  dsimp only
  refine ⟨?_,?_,?_,v,t⟩
  · rw [s.values.1,r.values.2.1,e];cases pass w c (n+1+i) 0 <;> rfl
  · rw [s.values.2.1,r.values.1,e];cases pass w c (n+1+i) 0 <;> rfl
  rw [r.values.2.2,s.values.2.2,e]
  cases pass w c (n+1+i) 0 <;> simp

end Rule30.Two.Feedback.Five.OutPort.Reuse

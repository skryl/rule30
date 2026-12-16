import Rule30.PentaTwinClock

/-! A fixed bit of the ordinary binary queue at each scheduled date
reports the halted predicate of the source after exactly n instructions.
The queue remains nonempty, including after indefinitely many reports. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program state)
open HiddenTile.Ivy.Fifo (line)
variable {Q : Type} [DecidableEq Q] {p : Program Q}

theorem arrives (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) (n : Nat) :
    ∃ w, Ready p (state p s n) (4^n*h) w ∧
      Tempo.Here d.P (bits d s h) 0 (d.tape w) (edgeTime d h n) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine ⟨input p s h,ready p s h e,?_⟩
    have b := Tempo.init d.P (d.tape (input p s h))
    rw [d.width,(ready p s h e).width] at b
    have a : edgeTime d h 0 = 5*(d.F*(2*h)) := by
      simp only [edgeTime,Nat.pow_zero,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
      rw [show 10=5*2 by rfl]
      ac_rfl
    rw [a]
    exact b
  | succ n ih =>
    obtain ⟨w,r,a⟩ := ih
    obtain ⟨v,u,f,g,t,_,_⟩ := r.step
    have l : 0<4^n*h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le (Nat.succ_pos _) e)
    have k := d.global l g (d.plain l f a).1
    rw [global_date] at k
    rw [Counter.state_next,Nat.pow_succ,Nat.mul_comm (4^n),Nat.mul_assoc]
    exact ⟨u,t,k⟩

theorem marked (x : Option (Symbol Q)) : (x.map mark).getD false = true ↔ x=some alarm := by
  cases x <;> simp [mark]

theorem reports (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) (n : Nat) :
    ∃ b : Bool, (line (Binary.source d.P) (bits d s h) (date d h n)).head?=some b ∧
      (b=true ↔ Two.stopped p (state p s n)) := by
  obtain ⟨w,r,a⟩ := arrives d s h e n
  obtain ⟨v,_,f,_,_,g,_⟩ := r.step
  have l : 0<4^n*h := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le (Nat.succ_pos _) e)
  have b := (d.plain l f a).2
  rw [plain_date] at b
  exact ⟨_,b,(marked _).trans g⟩

theorem sample (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) (n : Nat) :
    (line (Binary.source d.P) (bits d s h) (date d h n)).head?=some true ↔
      Two.stopped p (state p s n) := by
  obtain ⟨b,v,g⟩ := reports d s h e n
  rw [v,Option.some.injEq,g]

theorem never_empty (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) (t : Nat) :
    line (Binary.source d.P) (bits d s h) t ≠ [] := by
  intro a
  obtain ⟨b,v,_⟩ := reports d s h e t
  have f := Binary.blank d.P (bits d s h) t (date d h t - t) a
  rw [Nat.add_sub_of_le (date_bound d (h:=h) (Nat.lt_of_lt_of_le (Nat.succ_pos _) e) t)] at f
  rw [f] at v
  contradiction


omit [DecidableEq Q] in
theorem stopped_later {s : Two.Config Q} {n m : Nat} (g : Two.stopped p (state p s n))
    (l : n≤m) : Two.stopped p (state p s m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction j with
  | zero => exact g
  | succ j ih =>
    rw [←Nat.add_assoc,Counter.state_next]
    have e : p (state p s (n+j)).pc = .halt := ih
    rw [Two.step,e]
    exact ih

theorem retry (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) (service : Nat → Prop) (live : ∀m,∃n,m≤n ∧ service n) (cut : Nat) :
    (∃ n, cut≤n ∧ service n ∧
      (line (Binary.source d.P) (bits d s h) (date d h n)).head?=some true) ↔
    Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,_,_,k⟩
    exact ⟨n,(sample d s h e n).mp k⟩
  rintro ⟨m,z⟩
  obtain ⟨n,g,a⟩ := live (cut+m)
  exact ⟨n,by omega,a,(sample d s h e n).mpr (stopped_later (n:=m) z (by omega))⟩

theorem exact (d : Timing p) (s : Two.Config Q) (h : Nat)
    (e : 2^s.x+2^s.y+3≤h) :
    (∃ n, (line (Binary.source d.P) (bits d s h) (date d h n)).head?=some true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  simp only [sample d s h e,Halts,state]

end Rule30.Penta.Twin

import Rule30.DoubleRelayBobbinTrackLatchJitterStrobe

/-! The receiver keeps exactly one integer. It has no command index
or counter of retained observations. Its answer on every noisy
interval agrees with the ideal 63-bit guard receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Read
open HiddenTile.Ivy.Fifo (Word line)
open Strobe (received)
open Strobe.Guard (refresh)
set_option Elab.async false

variable {p : CTS.Program} {w : Word} {r g : Nat → Nat} {a e i j : Nat}

theorem after_success (b : ∀i,r i<r (i+1)) (u : r i<r j+21) :
    radius p r e (i+2)≤exponent p w r e j+4 := by
  have d : r (i+2-21)≤r j+1 := by
    by_cases l : i<19
    · rw [show i+2-21=0 by omega]
      have := Missing.ordered b _ _ (Nat.zero_le j)
      omega
    have x := Interval.grows b (i+2-21) 19
    rw [show i+2-21+19=i by omega] at x
    omega
  have t := limits p w r e j
  unfold radius level
  unfold level at t
  rw [if_neg (by omega)]
  omega

theorem after_failure (b : ∀i,r i<r (i+1)) (u : r (i+1)<r j+21) :
    radius p r e (i+2)≤exponent p w r e j-3 := by
  have d : i+2-21≤j := by
    by_cases f : j≤i+1
    · have := Strobe.Cache.distance b f
      omega
    omega
  have := Missing.ordered b _ _ d
  have t := limits p w r e j
  unfold radius level
  unfold level at t
  rw [if_neg (by omega)]
  omega

variable {P v : Word} {H : Prop}

theorem aligned (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) (i : Nat) :
    let p := table P
    let w := Weave.input v
    ∃j d,j≤i ∧ r i<r j+21 ∧
      Strobe.Guard.held (received p w r a e) i=received p w r a e j ∧
      state g i=pack d (g j) ∧ d+3≤exponent p w r e j ∧ radius p r e (i+1)≤d := by
  let p := table P
  let w := Weave.input v
  have live : ∀i,line p w i≠[] := h.ongoing
  have h0 : 284≤Missing.rank p := minimum P
  dsimp only
  induction i with
  | zero =>
    have t := limits p w r e 0
    unfold level at t
    have m : 282+3≤exponent p w r e 0 := by omega
    exact ⟨0,282,Nat.le_refl _,by omega,rfl,rfl,m,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨j,d,k,t,u,f,y,q⟩ := ih
    obtain ⟨m,n⟩ := measured live b h0 z k y q
    rw [Strobe.Guard.held,state,update,u,f,n,m]
    have l := Nat.lt_of_le_of_lt (Missing.ordered b _ _ k) (b i)
    by_cases s : refresh (received (table P) (Weave.input v) r a e (i+1)-
        received (table P) (Weave.input v) r a e j)=true
    · rw [if_pos s,if_pos s]
      rw [Strobe.Cache.compare _ _ b _ _ k] at s
      have a1 := spans h l e s
      have a2 := limits p w r e j
      have a3 := limits p w r e (i+1)
      unfold level at a2 a3
      have d1 : exponent p w r e j+4+3≤exponent p w r e (i+1) := by omega
      exact ⟨i+1,exponent p w r e j+4,Nat.le_refl _,by omega,rfl,rfl,d1,after_success b t⟩
    rw [if_neg s,if_neg s]
    rw [Strobe.Cache.compare _ _ b _ _ k] at s
    have lr : r (i+1)<r j+21 := Nat.lt_of_not_ge (fun v => s (Strobe.Guard.ready live v e))
    change d+3≤exponent p w r e j at y
    exact ⟨j,exponent p w r e j-3,by omega,lr,rfl,coarser (by omega) _,by change exponent p w r e j-3+3≤exponent p w r e j; omega,
      after_failure b lr⟩

theorem exact (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) :
    hits g=Strobe.Guard.hits (received (table P) (Weave.input v) r a e) := by
  funext i
  obtain ⟨j,d,k,_,u,f,y,q⟩ := aligned h b z i
  rw [hits,Strobe.Guard.hits,u,f,(measured (p:=table P) (w:=Weave.input v) h.ongoing b (minimum P) z k y q).1]

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) (n : Nat) :
    (∃k,n≤k ∧ hits g k=true) ↔ H := by
  rw [exact h b z]
  exact Strobe.Guard.detects h b a e n

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) (x : H) :
    ∃n,∀i,n≤i → ∃k,i≤k ∧ k<i+20 ∧ hits g k=true := by
  rw [exact h b z]
  exact Strobe.Guard.windows h b a e x

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Read

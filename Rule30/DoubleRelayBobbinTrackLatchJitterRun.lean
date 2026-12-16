import Rule30.DoubleRelayBobbinTrackLatchJitterRead

/-! All sufficiently accurate input streams give exactly the same
decisions as the ideal one-date listener. Lost observations are
arbitrary, and every retained observation may have a different error. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter
open HiddenTile.Ivy.Fifo (Word line)
open Interval (received)
set_option Elab.async false

variable {p : CTS.Program} {w : Word} {r g : Nat → Nat} {a e i j : Nat}

theorem after_success (b : ∀i,r i<r (i+1)) (u : r i<r j+20) :
    radius p r e (i+2)≤level p r e j+57 := by
  have := Missing.ordered b _ _ (show i+2-20≤i by omega)
  unfold radius level
  rw [if_neg (by omega)]
  omega

theorem after_failure (b : ∀i,r i<r (i+1)) (u : r (i+1)<r j+20) :
    radius p r e (i+2)≤level p r e j-3 := by
  have d : i+2-20≤j := by
    by_cases f : j≤i+1
    · have a := Interval.grows b j (i+1-j)
      rw [Nat.add_sub_of_le f] at a
      omega
    omega
  have := Missing.ordered b _ _ d
  unfold radius level
  rw [if_neg (by omega)]
  omega

theorem aligned (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1))
    (h : 284≤Missing.rank p) (z : Accurate p w r a e g) (i : Nat) :
    ∃j d,j≤i ∧ r i<r j+20 ∧
      Interval.Cache.held (received p w r a e) i=received p w r a e j ∧
      state g i=pack d (g j) ∧ d+3≤level p r e j ∧ radius p r e (i+1)≤d := by
  induction i with
  | zero =>
    exact ⟨0,281,Nat.le_refl _,by omega,rfl,rfl,by unfold level;omega,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨j,d,k,t,u,f,y,q⟩ := ih
    obtain ⟨m,n⟩ := measured live b h z k y q
    rw [Interval.Cache.held,state,update,u,f]
    rw [n,m,Interval.Cache.packet live b a e k]
    by_cases l : r j+20≤r (i+1)
    · rw [if_pos l]
      refine ⟨i+1,level p r e j+57,Nat.le_refl _,by omega,rfl,rfl,?_,after_success b t⟩
      unfold level
      omega
    rw [if_neg l]
    refine ⟨j,level p r e j-3,by omega,by omega,rfl,?_,by omega,
      after_failure b (Nat.lt_of_not_ge l)⟩
    exact coarser (by omega) _

theorem exact (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1))
    (h : 284≤Missing.rank p) (z : Accurate p w r a e g) :
    hits g=Interval.Cache.hits (received p w r a e) := by
  funext i
  obtain ⟨j,d,k,_,u,f,y,q⟩ := aligned live b h z i
  rw [hits,Interval.Cache.hits,u,f,(measured live b h z k y q).1]

variable {P v : Word} {H : Prop}

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) (n : Nat) :
    (∃k,n≤k ∧ hits g k=true) ↔ H := by
  rw [exact h.ongoing b (minimum P) z]
  exact Interval.Cache.detects h b a e n

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (z : Accurate (table P) (Weave.input v) r a e g) (x : H) :
    ∃n,∀i,n≤i → ∃k,i≤k ∧ k<i+20 ∧ hits g k=true := by
  rw [exact h.ongoing b (minimum P) z]
  exact Interval.Cache.windows h b a e x

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter

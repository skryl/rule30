import Rule30.DoubleRelayBobbinTrackSevenSupply

/-! The physical request schedule and first alarm date, including all
times between subslots. One high can advance only one checkpoint. -/
namespace Rule30.TrackChime.Seven
open Trio (bit)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false

variable {x : Row} {u : Nat → Bool} {n : Nat}

theorem request (g : Armed x) (n : Nat) :
    (Gate.asked x (4*n) ↔ reg x (4*n)=2) ∧
    (Gate.asked x (4*n+1) ↔ reg x (4*n)=1) ∧
    (Gate.asked x (4*n+2) ↔ active n=true ∧ reg x (4*n)=0) ∧
    ¬Gate.asked x (4*n+3) := by
  have f (j : Nat) (l : j<4) : focus (4*n+j)=pin (active n) j := by
    unfold focus pin
    rw [show (4*n+j)/4=n by omega,show (4*n+j)%4=j%4 by omega]
  rw [requested g,requested g,requested g,requested g,within n 2 (by decide),
    within n 1 (by decide),within n 0 (by decide),
    show focus (4*n)=pin (active n) 0 from f 0 (by decide),
    f 1 (by decide),f 2 (by decide),f 3 (by decide)]
  exact unique _ _ _ _ _

private theorem opens (p : Bool) (s : Trio.State) (a b c : Bool)
    (h : s≠3) (e : latch p s (choose s a b c)=3) :
    turn p 0 s a=3 := by decide +revert +kernel

theorem first (g : Armed x) (a : agrees x u)
    (before : ¬done u n) (now : done u (n+1)) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,4*n+1≤m ∧ t=1048576*m+15163 := by
  have b : reg x (4*n)≠3 := by
    rw [commute a]
    exact fun e => before ((finish ..).mp e)
  have h : reg x (4*(n+1))=3 := by rw [commute a,finish];exact now
  rw [block] at h
  have c : reg x (4*n+1)=3 := by rw [within n 0 (by decide)];exact opens _ _ _ _ _ b h
  rw [sensor g]
  constructor
  · rintro ⟨m,rfl,p⟩
    have z : ¬m≤4*n := fun l => b (holds p l)
    exact ⟨_,by omega,rfl⟩
  rintro ⟨m,l,rfl⟩
  exact ⟨_,rfl,holds c l⟩

theorem earliest (g : Armed x) (a : agrees x u)
    (before : ¬done u n) (now : done u (n+1)) (dense : Bool) :
    test count dense x (date n+1063739) ∧
      ∀t,t<date n+1063739 → ¬test count dense x t := by
  unfold date
  constructor
  · rw [first g a before now]
    exact ⟨4*n+1,Nat.le_refl _,by omega⟩
  intro t l b
  obtain ⟨m,h,e⟩ := (first g a before now dense t).mp b
  omega

end Rule30.TrackChime.Seven

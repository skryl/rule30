import Rule30.TrackEchoMachine

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
private theorem steps (h : Kind) (s : State) (t : Bool) :
    (h=1 → t=true → stutter.next h s t≠0) ∧
    (s≠0 → h=3 → t=true → stutter.next h s t=2 ∨ stutter.next h s t=3) ∧
    ((s=2 ∨ s=3) → h=1 → t=true → stutter.next h s t=3) ∧
    ((t=true → h=1 ∨ h=3) → (s≠0 → stutter.next h s t≠0) ∧
      (s=2 ∨ s=3 → stutter.next h s t=2 ∨ stutter.next h s t=3)) := by
  cases t <;> decide +revert +kernel

theorem clear.tagsAt (h : clear u phase a (n+1)) (x : a<n) :
    u n=true → mode 0 n=1 ∨ mode 0 n=3 := by
  rw [(tags _).1,(tags _).2]
  exact h _ x (by omega)

theorem clear.back (h : clear u phase a (n+1)) : clear u phase a n :=
  fun _ l e => h _ l (by omega)

theorem begins (h : first u phase n) : state u n≠0 := by
  induction n with
  | zero => obtain ⟨a,v,_⟩ := h;omega
  | succ n ih =>
    obtain ⟨a,l,t,q⟩ := h
    obtain ⟨x,_,_,z⟩ := steps (mode 0 n) (state u n) (u n)
    rw [advance]
    by_cases e : a=n
    · subst a;exact x ((tags _).1.mpr t.2) t.1
    exact (z (q.tagsAt (by omega))).1 (ih ⟨a,by omega,t,q.back⟩)

theorem follows (h : second u phase n) : state u n=2 ∨ state u n=3 := by
  induction n with
  | zero => obtain ⟨a,b,_,v,_⟩ := h;omega
  | succ n ih =>
    obtain ⟨a,b,l,m,t,w,q⟩ := h
    obtain ⟨_,y,_,z⟩ := steps (mode 0 n) (state u n) (u n)
    rw [advance]
    by_cases e : b=n
    · subst b
      exact y (begins ⟨a,l,t,q.back⟩) ((tags _).2.mpr w.2) w.1
    exact (z (q.tagsAt (by omega))).2 (ih ⟨a,b,l,by omega,t,w,q.back⟩)

theorem detects (u : Nat → Bool) :
    (∃n,scan stutter u 0 n=3) ↔ matchWord u phase := by
  constructor
  · rintro ⟨n,p⟩
    exact (sound u n).2.2 p
  rintro ⟨n,h,g⟩
  refine ⟨n+1,?_⟩
  exact (steps (mode 0 n) (state u n) (u n)).2.2.1
    (follows h) ((tags _).1.mpr g.2) g.1

end Rule30.TrackEcho

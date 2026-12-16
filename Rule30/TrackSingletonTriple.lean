import Rule30.TrackSingletonTerminal

/-! All three live writes on the compiled terminal path give the
same moving rank. For commands more than six from the end these
are the only lows. -/
namespace Rule30.TrackSingleton
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word queue tip)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

variable (q : Clock) {P w : Word} {k H : Nat}

theorem warn (e : state P w k=Timing.warning P) :
    contact q k (queue P w k)=false ∧ ahead k=30 := by
  have v : queue P w k=true::pad 9 := congrArg CTS.Config.tape e
  have h := phase (P:=P) (w:=w) (k:=k) (by rw [v];simp)
  rw [e] at h
  change 2=k%8 at h
  have a : goal k=10 ∧ ahead k=30 := by rw [goal,ahead,←h];decide
  exact ⟨(response _ _ _ (by omega) (by rw [v,a.1];decide)).mpr
    ⟨by rw [v,a.1];rfl,by rw [v];rfl⟩,a.2⟩

theorem close (e : state P w k=closing P) :
    contact q k (queue P w k)=false ∧ ahead k=20 := by
  have v : queue P w k=true::pad 7 := congrArg CTS.Config.tape e
  have h := phase (P:=P) (w:=w) (k:=k) (by rw [v];simp)
  rw [e] at h
  change 4=k%8 at h
  have a : goal k=8 ∧ ahead k=20 := by rw [goal,ahead,←h];decide
  exact ⟨(response _ _ _ (by omega) (by rw [v,a.1];decide)).mpr
    ⟨by rw [v,a.1];rfl,by rw [v];rfl⟩,a.2⟩

theorem send (e : state P w k=pulse P) :
    contact q k (queue P w k)=false ∧ ahead k=10 := by
  have v : queue P w k=true::pad 9 := congrArg CTS.Config.tape e
  have h := phase (P:=P) (w:=w) (k:=k) (by rw [v];simp)
  rw [e] at h
  change 6=k%8 at h
  have a : goal k=10 ∧ ahead k=10 := by rw [goal,ahead,←h];decide
  exact ⟨(response _ _ _ (by omega) (by rw [v,a.1];decide)).mpr
    ⟨by rw [v,a.1];rfl,by rw [v];rfl⟩,a.2⟩

theorem exact (a : Approaches P w) (hP : 0<P.length) (h : Ends (boundary P w) H)
    (l : k+6<H) :
    contact q k (queue P w k)=false ↔ H=k+30 ∨ H=k+20 ∨ H=k+10 := by
  constructor
  · intro e
    rcases accepted q hP e with u|⟨d,_,f,u⟩
    · have m := h.unique u
      have r := positions k
      have := (opportunity _ _ _ e).2.1
      omega
    have := h.unique u
    omega
  rintro (m|m|m)
  · rw [m] at h
    exact (warn q ((a.thirty hP k).mpr h)).1
  · rw [m] at h
    exact (close q ((a.twenty hP k).mpr h)).1
  rw [m] at h
  exact (send q ((a.ten hP k).mpr h)).1

theorem train (a : Approaches P w) (hP : 0<P.length)
    (h : Ends (boundary P w) H) :
    30≤H ∧ ∀d,d=30 ∨ d=20 ∨ d=10 →
      let k := H-d
      contact q k (queue P w k)=false ∧ rank k=3*H+1 ∧
      (queue P w k).head?=some true := by
  obtain ⟨j,e⟩ := (a h.terminal).warning hP
  have v := h.unique ((a.thirty hP j).mp e)
  refine ⟨by omega,?_⟩
  intro d hd
  have m := (exact q a hP h (k:=H-d) (by omega)).mpr (by omega)
  have l : H=H-d+ahead (H-d) := by
    rcases accepted q hP m with z|⟨u,_,b,z⟩
    · exact h.unique z
    have := h.unique z
    omega
  dsimp only
  refine ⟨m,by unfold rank place;omega,?_⟩
  have t := warn_triple e
  have g : ∀k, (queue P w k).head?=some true ↔ High (boundary P w) k := fun _ => Iff.rfl
  rw [g]
  rcases hd with rfl|rfl|rfl
  · rw [show H-30=j by omega];exact t.1
  · rw [show H-20=j+10 by omega];exact t.2.1
  rw [show H-10=j+20 by omega];exact t.2.2

theorem live (hP : 0<P.length)
    (h : ¬Weave.Stops (machine P).compile (false,w)) (k : Nat) :
    contact q k (queue P w k)=true := by
  cases m : contact q k (queue P w k)
  · rcases accepted q hP m with u|⟨_,_,_,u⟩ <;> exact False.elim (h u.terminal)
  rfl

end Rule30.TrackSingleton

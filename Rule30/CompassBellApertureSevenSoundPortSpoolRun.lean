import Rule30.CompassBellApertureSevenSoundPortSpoolCursor

/-! All original commands and the two eventual regimes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane)

variable {x : Row} {i k r t : Nat} {a : Bool}

theorem refresh (h : Frame (run x t) .a i 0 true) :
    walk x ⟨t,lane i⟩ 4=⟨t+26,lane i⟩ ∧
    iterateSource CTS.next (state .a i 0 true) 4=state .a i 0 true ∧
    Frame (run x (t+26)) .a i 0 true := by
  have l := h.live rfl rfl
  have u : ¬CTS.halted (state .a i 0 true) := by rintro ⟨⟩
  have b := h.nextB u
  rw [←run_add] at b
  have c := b.nextC
  rw [←run_add] at c
  have d := c.nextD
  rw [←run_add] at d
  refine ⟨?_,?_,?_⟩
  · rw [walk,nextA h u,walk,nextB b,walk,nextC c,walk,nextLive d];rfl
  · cases i
    · omega
    rw [iterateSource,liveA,iterateSource,liveB,iterateSource,liveC,iterateSource,liveD]
    rfl
  have g := d.returnA
  rwa [←run_add,show t+5+6+6+9=t+26 by omega] at g

theorem forever (r : Nat) (g : 0<r) (j : Nat) :
    scan r true (4*(r+j))=⟨time r+26*j,lane r⟩ ∧
    source r true (4*(r+j))=state .a r 0 true ∧
    Frame (run (seed r true) (time r+26*j)) .a r 0 true := by
  induction j with
  | zero =>
    have e := atLap r true (.inl g) r (by simp [limit])
    simpa [limit] using e
  | succ j ih =>
    obtain ⟨d,e,f⟩ := ih
    obtain ⟨p,u,z⟩ := refresh f
    unfold scan at d
    unfold source at e
    rw [show 4*(r+(j+1))=4*(r+j)+4 by omega,
      show time r+26*(j+1)=time r+26*j+26 by omega]
    exact ⟨by rw [scan,walkAdd,d,p],by rw [source,sourceAdd,e,u],z⟩

theorem positive (r : Nat) :
    scan r false (8*r)=⟨time (2*r),lane (2*r)⟩ ∧
    CTS.halted (source r false (8*r)) ∧
    empty (run (seed r false) (time (2*r))) (lane (2*r))=true ∧
    First (seed r false) (lane (2*r)) (time (2*r)+23) ∧
    Pulse (run (seed r false) (time (2*r)+23)) (lane (2*r)) := by
  have v := atLap r false (.inr rfl) (2*r) (by simp [limit])
  rw [show 4*(2*r)=8*r by omega,show limit r false=2*r from rfl,Nat.sub_self] at v
  have z := (Stride.setupPulse (3*r) r).arrival (2+13*(2*r))
  rw [show lane (3*r+r)+82-41*↑(2+13*(2*r):Nat)=lane (2*r) by unfold lane;omega,
    show 129*(2+13*(2*r))=time (2*r)+23 by unfold time;omega] at z
  exact ⟨v.1,by rw [v.2.1];rfl,v.2.2.last.e,z⟩

theorem nextSource (r : Nat) (a : Bool) (j : Nat) :
    source r a (j+1)=CTS.next (source r a j) := by
  rw [source,sourceAdd];rfl

theorem firstFour (h : ok r a) (e : i<limit r a) :
    let k := limit r a-i
    source r a (4*i)=state .a i k a ∧
    source r a (4*i+1)=state .b i k a ∧
    source r a (4*i+2)=state .c i k a ∧
    source r a (4*i+3)=state .d i k a := by
  have z := (atLap r a h i (by omega)).2.1
  dsimp only
  rw [show limit r a-i=limit r a-i-1+1 by omega] at z ⊢
  rw [z,nextSource,nextSource r a (4*i+1),nextSource r a (4*i+2)]
  rw [nextSource,nextSource r a (4*i+1),nextSource,z,push,shift,skip]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem prior (r : Nat) (j : Nat) (l : j<8*r) : ¬CTS.halted (source r false j) := by
  let i := j/4
  have e : i<limit r false := by simp [i,limit];omega
  obtain ⟨u,v,w,z⟩ := firstFour (.inr rfl) e
  rw [show limit r false-i=limit r false-i-1+1 by omega] at u v w z
  have a : j=4*i ∨ j=4*i+1 ∨ j=4*i+2 ∨ j=4*i+3 := by unfold i;omega
  rcases a with a|a|a|a
  · rw [a,u]
    rintro ⟨⟩
  · rw [a,v]
    rintro ⟨⟩
  · rw [a,w]
    rintro ⟨⟩
  rw [a,z]
  rintro ⟨⟩

theorem never (r : Nat) (h : 0<r) (j : Nat) : ¬CTS.halted (source r true j) :=
  fun z=>Bool.false_ne_true ((decision r true (.inl h)).mp ⟨j,z⟩).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool

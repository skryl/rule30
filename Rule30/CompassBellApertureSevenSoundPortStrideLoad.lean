import Rule30.CompassBellApertureSevenSoundPortStrideStep

/-! Both rows have the same packet bits and the same periodic west.
Raising exactly site 533n+7 loads the final one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Packet Watched.Control.Seven.Edge

def setup (m n : Nat) := lay (lane (m+n)+82) 11 0xadb
def install (m n : Nat) (a : Bool) :=
  if a then Sentry.flip (setup m n) (lane n+7) else setup m n
def entrance (m n : Nat) := lane n-lane m

variable {x : Row} {b : Int} {p a : Bool} {m k n t : Nat}

theorem setupPulse (m n : Nat) : Pulse (setup m n) (lane (m+n)+82) :=
  ⟨lower _ _ _,fun i _=>(upper _ _ _ i).symm⟩

theorem setupGround (m n : Nat) : Lower (setup m n) (lane n+41) 12 := by
  have e := lowerMany (setupPulse m n).1 (13*m+1)
  rw [show lane (m+n)+82-41*↑(13*m+1:Nat)=lane n+41 by unfold lane;omega] at e
  exact e.phase (by omega)

theorem input (m n : Nat) (a : Bool) :
    install m n a (lane n+7)=a ∧
    ∀i,i≠lane n+7 → install m n a i=setup m n i := by
  have q : setup m n (lane n+7)=false := by
    rw [show lane n+7=lane n+41-↑(34:Nat) by omega,setupGround]
    decide +kernel
  cases a
  · exact ⟨q,fun _ _=>rfl⟩
  exact ⟨by simp [install,Sentry.flip,Tower.trial,q],
    fun i l=>by simp [install,Sentry.flip,Tower.trial,l]⟩

theorem startLock (m n : Nat) : Locked (install m n true) (lane n) 0 := by
  have e := (setupGround m n).west
  rw [show lane n+41-41=lane n by omega] at e
  have l : Lower (setup m n) (lane n) 0 := e.phase (by decide)
  refine ⟨?_,0x2dc,by decide,?_⟩
  · intro i
    rw [(input m n true).2 _ (by omega),l]
  have c : ∀i : Fin 11,(0x2dc:Nat).testBit i.val =
      if i.val=6 then true else ground 12 (40-i.val) := by decide +kernel
  intro i hi
  have f := c ⟨i,hi⟩
  dsimp only at f
  rw [f]
  split
  · rw [show lane n+1+↑i=lane n+7 by omega,(input m n true).1]
  rw [(input m n true).2 _ (by omega),show lane n+1+↑i=lane n+41-↑(40-i:Nat) by omega,
    setupGround]

theorem loaded (m n : Nat) (a : Bool) :
    Frame (run (install m n a) 255) (entrance m n) false m a := by
  refine ⟨⟨n,by unfold entrance;omega⟩,?_⟩
  cases a with
  | false =>
    have e := (setupPulse m n).transfer.2
    rw [show lane (m+n)+82-41=entrance m n+lane (rail m false)+41 by
      simp [entrance,lane,rail];omega] at e
    exact ⟨_,e,by rw [←run_add];rfl⟩
  | true =>
    rw [show entrance m n+lane (rail m true)=lane n by simp [entrance,rail]]
    exact lockMore (startLock _ _) 255 (by decide)

theorem initial (m n : Nat) (a : Bool) :
    Running (whole m a) (run (install m n a) 255) (entrance m n) :=
  ⟨false,m,a,rfl,loaded m n a⟩

theorem wall (m n : Nat) (a : Bool) : Lower (install m n a) 0 0 := by
  cases a
  · have e := (setupGround m n).west
    rw [show lane n+41-41=0+lane n by omega] at e
    exact behind (e.phase (by decide))
  have e := (startLock m n).1
  rw [show lane n=0+lane n by omega] at e
  exact behind e

theorem sent (m n : Nat) :
    First (install m n false) 0 (258+1677*(m+n)) ∧
      Pulse (run (install m n false) (258+1677*(m+n))) 0 := by
  have e := (setupPulse m n).arrival (2+13*(m+n))
  rw [show lane (m+n)+82-41*↑(2+13*(m+n):Nat)=0 by unfold lane;omega,
    show 129*(2+13*(m+n))=258+1677*(m+n) by omega] at e
  exact e

theorem closed (m n : Nat) (t : Nat) : ¬hit (run (install m n true) t) 0 := by
  have e := (startLock m n).forever (13*n) t
  rw [show lane n-41*↑(13*n:Nat)=0 by unfold lane;omega] at e
  exact e

theorem before (m n : Nat) (a : Bool) : Dark (install m n a) 255 := by
  intro i l
  apply Sound.silent (t:=0+i)
  apply (quietFace (wall m n a) _).1
  intro j q
  cases a
  · exact (sent m n).1.2 _ (by omega)
  exact closed _ _ _

theorem firstBreak (m n : Nat) :
    Sound.Break (install m n false) (259+1677*(m+n)) := by
  have f := (sent m n).1
  rw [show 259+1677*(m+n)=258+1677*(m+n)+1 by omega]
  exact Sound.failure (wall _ _ _) ⟨(atZero _).mpr f.1,fun i l h=>f.2 i l ((atZero _).mp h)⟩
    (by omega) (by omega)

theorem running (m n : Nat) :
    Sound.Rings (install m n true) ∧ ¬Sound.alarmBit.eventually (install m n true) := by
  have g (t : Nat) : Lower (run (install m n true) t) 0 t :=
    Sound.Quiet.lower (fun j _ h=>closed _ _ j ((atZero _).mp h)) (wall _ _ _)
  exact ⟨fun t=>Sound.normal (g t),fun ⟨j,h⟩=>Sound.silent (g j) h⟩

theorem exact (m n : Nat) (a : Bool) :
    Halts CTS.next CTS.halted (whole m a) ↔ Sound.alarmBit.eventually (install m n a) := by
  rw [sim.correct (show sim.Rel (whole m a) (run (install m n a) 255) from
    ⟨_,initial m n a⟩)]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨255+t,by rwa [run_add]⟩
  rintro ⟨t,h⟩
  have l : ¬t<255 := fun e=>before m n a t e h
  exact ⟨t-255,by rwa [←run_add,show 255+(t-255)=t by omega]⟩

theorem decision (m : Nat) (a : Bool) :
    Halts CTS.next CTS.halted (whole m a) ↔ a=false := by
  rw [exact m m a]
  cases a
  · exact iff_of_true ⟨_,(firstBreak m m).first.1⟩ rfl
  exact iff_of_false (running _ _).2 (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

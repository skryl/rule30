import Rule30.CompassBellApertureSevenSoundPortStrideEnd

/-! A causal choice a single tick before the last input is consumed.
The two rows differ only in the actual head cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Packet Watched.Control.Seven.Edge

def latch (m n : Nat) := run (install m n false) (226+1677*m)
def setHead (x : Row) (b : Int) (a : Bool) := Tower.trial x (b+6) a

variable {x : Row} {b : Int} {m n : Nat}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem prepared (m n : Nat) :
    Lower (latch m n) (lane n) 5 ∧ Has (latch m n) (lane n+1) 12 0x308 := by
  have s := ((setupPulse m n).arrival (1+13*m)).2
  have a := (s.transfer.1.1 97 (by decide)).1
  have q := Prime.sample s (m:=12) (i:=97) (w:=0x308) (by decide) (by decide +kernel)
  rw [show lane (m+n)+82-41*↑(1+13*m:Nat)-41=lane n by unfold lane;omega,
    ←run_add,show 129*(1+13*m)+97=226+1677*m by omega] at a q
  exact ⟨a.phase (by decide),q⟩

theorem openData (m n : Nat) :
    head (latch m n) (lane n)=false ∧ setHead (latch m n) (lane n) false=latch m n := by
  have h := (prepared m n).2 5 (by decide)
  rw [show lane n+1+↑(5:Nat)=lane n+6 by omega] at h
  have r : latch m n (lane n+6)=false := h.symm
  refine ⟨r,?_⟩
  funext i
  rw [setHead,Tower.trial]
  split
  · subst i;exact r.symm
  rfl

theorem closeData (h : Lower x b 5) (q : Has x (b+1) 12 0x308) :
    Locked (Rule30.step (setHead x b true)) b 6 := by
  have f : Lower (setHead x b true) b 5 := by
    intro i
    rw [setHead,Tower.trial,if_neg (by omega),h]
  have d : ¬hit (setHead x b true) b := by
    have a := q 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at a
    rintro ⟨_,c⟩
    rw [setHead,Tower.trial,if_neg (by omega),←a] at c
    contradiction
  have u : Has (setHead x b true) b 13 0x650 := by
    have a : ∀i : Fin 12,(0x650:Nat).testBit (i.val+1)=
        if i.val=5 then true else (0x308:Nat).testBit i.val := by decide +kernel
    intro i l
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,f.current];rfl
    | succ j =>
      simp only [setHead,Tower.trial,show (b+1+↑j=b+6) ↔ j=5 by omega,
        a ⟨j,by omega⟩,show b+↑(j+1:Nat)=b+1+↑j by omega,←q j (by omega)]
  refine ⟨f.next d,0x5ec,by decide,?_⟩
  have e := u.after (m:=11) 1 (by decide)
  have g : ∀i : Fin 11,(0x5ec:Nat).testBit i.val=(evolve 0x650 1).testBit i.val :=
    by decide +kernel
  intro i l
  exact (g ⟨i,l⟩).trans (e _ l)

theorem choose (m n : Nat) (h : 0<m) (a : Bool) :
    let z := setHead (latch m n) (lane n) a
    head z (lane n)=a ∧ Frame (Rule30.step z) (lane n) true 0 a ∧
    head (Rule30.step z) (lane n)=a ∧ writes (Rule30.step z) (lane n)=a ∧
    Correct (Rule30.step z) (lane n) (half 0 a) := by
  dsimp only
  have u : Frame (Rule30.step (setHead (latch m n) (lane n) a)) (lane n) true 0 a := by
    cases a
    · rw [(openData m n).2]
      have q := (last m n false h).2.2
      rw [show readTime m=226+1677*m+1 by unfold readTime;omega,run] at q
      exact q
    obtain ⟨l,e⟩ := prepared m n
    refine ⟨⟨n,by simp [lane]⟩,?_⟩
    rw [show lane n+lane (rail 0 true)=lane n by simp [rail,lane]]
    exact closeData l e
  exact ⟨by simp [head,setHead,Tower.trial],u,u.center.h,
    by rw [writes,u.center.o,u.center.h];rfl,u.correct⟩

theorem late (m n : Nat) (h : 0<m) (a : Bool) :
    let z := setHead (latch m n) (lane n) a
    (Sound.alarmBit.eventually z ↔ a=false) ∧
    (if a then Frame (run z 3) (lane n) false 0 true
      else Frame (run z 29) (lane n) false 0 false) := by
  dsimp only
  have u := (choose m n h a).2.1
  cases a with
  | false =>
    have g := u.wait
    have y : Running (whole 0 false) _ _ := ⟨false,0,false,rfl,g⟩
    obtain ⟨k,_,_,_,f⟩ := y.finish rfl
    refine ⟨iff_of_true ⟨1+28+(4+1677*k),?_⟩ rfl,?_⟩
    · rw [run_add _ (1+28) _,run_add _ 1 28];exact f
    rw [show 29=1+28 by decide,run_add];exact g
  | true =>
    have g := u.write
    refine ⟨iff_of_false ?_ (by decide),?_⟩
    · rintro ⟨t,f⟩
      cases t with
      | zero =>
        have q := (prepared m n).1
        rw [show lane n=0+lane n by omega] at q
        have l := behind q
        apply Sound.silent (t:=5) (s:=setHead (latch m n) (lane n) true) _ f
        intro i
        rw [setHead,Tower.trial,if_neg (by unfold lane;omega),l]
      | succ j =>
        rw [show j+1=1+j by omega,run_add] at f
        exact u.dark (u:=j+1) (.inl rfl) j (by omega) f
    rw [show 3=1+2 by decide,run_add];exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

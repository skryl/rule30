import Rule30.CompassBellApertureSevenSoundPortMeet

/-! At the recurrent test phase, the first departure of the
east-boundary field from the background is exactly 16 sites
beyond the station. At the corresponding approach eight ticks
earlier, seventeen sites beyond the station are still ordinary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def Approach (x : Row) (b : Int) (s : Nat) :=
  ∃y,Pulse y (b+41) ∧ run y s=x

variable {x : Row} {b : Int} {m n j k t s p : Nat}

theorem incoming (h : j≤n) (s : Nat) :
    Approach (run (east n) (129+1677*j+s)) (lane (n-j)) s := by
  have a := ((Stride.setupPulse n 0).arrival (1+13*j)).2
  rw [show lane (n+0)+82-41*↑(1+13*j:Nat)=lane (n-j)+41 by unfold lane;omega,
    show 129*(1+13*j)=129+1677*j by omega] at a
  exact ⟨_,a,by rw [←run_add];rfl⟩

theorem Approach.lower (a : Approach x b s) (l : s<129)
    (e : (12+s)%13=p%13) : Lower x b p := by
  obtain ⟨y,q,rfl⟩ := a
  have z := (q.transfer.1.1 _ l).1
  rw [show b+41-41=b by omega] at z
  exact z.phase e

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem Approach.before (a : Approach x b 56) : Has x (b+1) 17 0xe74a := by
  obtain ⟨y,q,rfl⟩ := a
  rw [show b+1=b+41-41+1 by omega]
  exact Prime.sample q (by decide) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem Approach.during (a : Approach x b 64) : Has x (b+1) 16 0xaf16 := by
  obtain ⟨y,q,rfl⟩ := a
  rw [show b+1=b+41-41+1 by omega]
  exact Prime.sample q (by decide) (by decide +kernel)

theorem standard (k t : Nat) {z d : Nat} (v : d≤41)
    (a : ∀i : Fin d,z.testBit i.val=ground (t+12) (40-i.val)) :
    Has (run Compare.base t) (lane k+1) d z := by
  have e := lowerMany (Sound.Port.restored (k+1) t) 12
  rw [show Compare.origin (k+1)-41*↑(12:Nat)=lane k+41 by unfold Compare.origin lane;omega] at e
  intro i hi
  rw [show lane k+1+↑i=lane k+41-↑(40-i:Nat) by omega,e]
  exact a ⟨i,hi⟩

theorem ordinary {z d : Nat} (r : Lower x (lane k) p) (a : Has x (lane k+1) d z)
    (q : Has (run Compare.base t) (lane k+1) d z) (e : p%13=t%13) :
    West x (run Compare.base t) (lane k+↑d) := by
  intro i hi
  by_cases h : i≤lane k
  · obtain ⟨u,rfl⟩ : ∃u : Nat,i=lane k-↑u := ⟨(lane k-i).toNat,by omega⟩
    have g : Lower (run Compare.base t) (lane k) t := Sound.Port.restored k t
    rw [r.phase e,g]
  obtain ⟨u,rfl⟩ : ∃u : Nat,i=lane k+1+↑u := ⟨(i-lane k-1).toNat,by omega⟩
  exact (a u (by omega)).symm.trans (q u (by omega))

theorem nearby (l : j≤n) :
    West (run (east n) (date j-8)) (run Compare.base (date j-8)) 17 := by
  have a := incoming l 56
  rw [show 129+1677*j+56=date j-8 by unfold date;omega] at a
  have c : Has (run Compare.base (date j-8)) (lane (n-j)+1) 17 0xe74a := by
    apply standard _ _ (by decide)
    simp only [show ∀u,ground (date j-8+12) u=ground 2 u by
      intro u;simp only [ground,field,show (date j-8+12)%13=2 by unfold date;omega]]
    decide +kernel
  exact (ordinary (a.lower (p:=3) (by decide) (by decide)) a.before c
    (by unfold date;omega)).trim (by unfold lane;omega)

theorem close (l : j≤n) :
    West (run (east n) (date j)) (run Compare.base (date j)) (lane (n-j)+15) ∧
    run (east n) (date j) (lane (n-j)+16)=true ∧
    run Compare.base (date j) (lane (n-j)+16)=false := by
  have a := incoming l 64
  rw [show 129+1677*j+64=date j by unfold date;omega] at a
  have c : Has (run Compare.base (date j)) (lane (n-j)+1) 16 0x2f16 := by
    apply standard _ _ (by decide)
    simp only [show ∀u,ground (date j+12) u=ground 10 u by
      intro u;simp only [ground,field,show (date j+12)%13=10 by unfold date;omega]]
    decide +kernel
  have e : Has (run Compare.base (date j)) (lane (n-j)+1) 15 0xaf16 :=
    c.replace (by decide) (by decide +kernel)
  exact ⟨ordinary (a.lower (p:=11) (by decide) (by decide))
    (a.during.replace (by decide) (by decide +kernel)) e (by unfold date;omega),
    (a.during 15 (by decide)).symm,(c 15 (by decide)).symm⟩

theorem steady (l : t≤contact n) : Lower (run (east n) t) 0 t := by
  have a : First (east n) 0 (contact n) := (Stride.sent n 0).1
  exact Sound.Quiet.lower (fun i hi e=>a.2 i (by omega) ((atZero _).mp e)) (Stride.wall n 0 false)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet

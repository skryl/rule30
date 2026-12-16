import Rule30.CompassQueueFlareResendTrace

/-! A late arrival or three distinct arrivals force a heartbeat break.
The input row has an arbitrary eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
variable {x : Row} {a : Int} {j k n t : Nat}

theorem unavoidable (h : Rest x a) (e : ∀ i<j+2,¬doubleLow x a i) :
    data x a (j+2) → opened x a (j+2) := by
  have w (i : Nat) (l : i≤j+2) : Waiting (run x (11*i)) a :=
    Port.resting h (h.quiet.mpr (fun s u => e s (by omega)))
  have field (u : Nat) (l : u<31) :
      run (run x (11*j)) u (a+4)=frameBit u := by
    have q := ((w (j+u/11) (by omega)).mid (u%11) (by omega)).1 (a+4) (by omega)
    rw [←run_add,show 11*(j+u/11)+u%11=11*j+u by omega,run_add] at q
    exact q.trans (same (by omega))
  have p (i : Nat) (l : i<2) : ¬doubleLow (run x (11*j)) a i := by
    rw [doubleLow,←run_add,show 11*j+(11*i+9)=11*(j+i)+9 by omega]
    exact e (j+i) (by omega)
  have f := safe (w j (by omega)) field p
  rw [data,opened,←run_add,show 11*j+(11*2+9)=11*(j+2)+9 by omega] at f
  exact f

theorem onlyTwo (h : Rest x a) (p : ∀ i≤t,¬Port.pulse (run x i) a)
    (q : arrival (run x t) a) : t=9 ∨ t=20 := by
  have e := h.prior (t:=t) (fun i l => p i (by omega))
  have g := (h.phase e).mp q.1
  by_cases l : t/11<2
  · omega
  have v : ∀ i<t/11-2+2,¬doubleLow x a i := by
    rw [show t/11-2+2=t/11 by omega]
    exact e
  have d : data x a (t/11-2+2) := by
    rw [data,show 11*(t/11-2+2)+9=t by omega]
    exact q.2
  have z := unavoidable h v d
  rw [opened,show 11*(t/11-2+2)+9=t by omega] at z
  exact False.elim (p t (by omega) ⟨q.1,z,q.2⟩)

theorem firstCatch (h : Rest x a) (l : 31≤t) (q : arrival (run x t) a) :
    ∃ u≤t,Port.firstPulse x a u := by
  have earlier (k : Nat) (p : Port.pulse (run x k) a) :
      ∃ u≤k,Port.firstPulse x a u := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : ∃ u<k,Port.pulse (run x u) a
      · obtain ⟨u,b,g⟩ := e
        obtain ⟨r,d,f⟩ := ih u b g
        exact ⟨r,by omega,f⟩
      exact ⟨k,by omega,p,fun i hi v => e ⟨i,hi,v⟩⟩
  apply Classical.byContradiction
  intro p
  have b : ∀ i≤t,¬Port.pulse (run x i) a := by
    intro i l u
    obtain ⟨r,d,f⟩ := earlier i u
    exact p ⟨r,by omega,f⟩
  have := onlyTwo h b q
  omega

theorem third (h : Rest x (site n)) {u v : Nat} (f : u<v) (g : v<t)
    (b : arrival (run x u) (site n)) (c : arrival (run x v) (site n))
    (d : arrival (run x t) (site n)) :
    ∃ i≤t+30+26*n,Column.Heartbeat.breaks x i := by
  have caught : ∃ i≤t,Port.firstPulse x (site n) i := by
    apply Classical.byContradiction
    intro p
    have y (i : Nat) (l : i≤t) : ¬Port.pulse (run x i) (site n) := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        exact fun r => p ⟨i,l,r,fun j hj => ih j hj (by omega)⟩
    have e := onlyTwo h (fun i hi => y i (by omega)) b
    have q := onlyTwo h (fun i hi => y i (by omega)) c
    have r := onlyTwo h y d
    omega
  obtain ⟨j,r,e⟩ := caught
  refine ⟨j+30+26*n,by omega,?_⟩
  rw [Column.Heartbeat.first_miss h.ready.armed,h.delay]
  exact ⟨j,e,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

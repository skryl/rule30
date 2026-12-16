import Rule30.WatchHeadCanalSoloArmedVeto

/-! The three examples use the same initial plate, distance and
detector. Every cell strictly beyond the 284-bit record is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

variable {x : Row} {j : Int}

theorem rings (a : ∀i<j,x i=Steer.wall j i) (l : 137≤j)
    {k : Nat} (g : Launch (run x (11*k)) (j+↑k)) : Alarm x := by
  apply Classical.byContradiction
  intro h
  exact g.disrupt (by omega) ((unbroken a l h).later (by omega))

theorem delayed (h : Prefix x j 284 seed) (l : 137≤j) :
    (∀u<19,Live (run x (11*u)) (j+↑u)) ∧
    run x 198 (j+51)=false ∧
    Prefix (run x 209) (j+19) 32 F ∧
    Alarm x ∧ (∀t,changed x j t 0=beatAt j t 0) := by
  have a : Prefix (run x 198) (j+18) 39 contact := (recorded h lastLive).1
  have b := send a
  rw [←run_add,show j+18+1=j+19 by omega] at b
  have y : Prefix (run x 209) (j+19) 32 F := b
  have z := point a
  rw [show j+18+33=j+51 by omega] at z
  refine ⟨?_,z,y,rings h.west l (k:=19) (.inr (.inr y)),prevented h (by omega)⟩
  intro u p
  by_cases e : u<18
  · exact (recorded h lastLive).2 u e
  rw [show u=18 by omega]
  exact .inr (a.shorten (by decide) (by decide))

theorem sooner (h : Prefix x j 284 earlySeed) (l : 137≤j) :
    (∀u<15,Live (run x (11*u)) (j+↑u)) ∧
    Prefix (run x 165) (j+15) 32 C ∧ Alarm x :=
  ⟨(recorded h earlyYes).2,(recorded h earlyYes).1,
    rings h.west l (k:=15) (.inl (recorded h earlyYes).1)⟩

theorem control (h : Prefix x j 284 other) (l : 137≤j) :
    (∀u<21,Live (run x (11*u)) (j+↑u)) ∧
    Prefix (run x 198) (j+18) 32 B ∧ run x 198 (j+51)=true ∧
    Present (run x 231) (j+21) true ∧
    Quiet x j ∧ ¬Alarm x := by
  have p := (recorded h longer).1
  have q := finish h longer (by omega)
  have a : Prefix (run x 198) (j+18) 34 (Plan.Packed.join 1 32 B 2) := (recorded h still).1
  have d := a.packet 33 (by decide)
  rw [show j+18+↑(33:Nat)=j+51 by omega] at d
  exact ⟨(recorded h longer).2,a.shorten (by decide) (by decide),
    d.symm.trans (by decide),⟨p.west,p.packet⟩,q,quiet q⟩

def install (j : Int) (w : Nat) (z : Row) : Row := fun i =>
  if i<j then Steer.wall j i else if i<j+284 then w.testBit (i-j).toNat else z i

theorem loaded (j : Int) (w : Nat) (z : Row) :
    Prefix (install j w z) j 284 w := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i l
  rw [install,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]

theorem three (j : Int) (z : Row) (l : 137≤j) :
    Alarm (install j seed z) ∧ Alarm (install j earlySeed z) ∧ ¬Alarm (install j other z) :=
  ⟨(delayed (loaded ..) l).2.2.2.1,(sooner (loaded ..) l).2.2,(control (loaded ..) l).2.2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed

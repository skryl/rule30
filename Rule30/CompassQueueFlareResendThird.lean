import Rule30.CompassQueueFlareResendTwo

/-! Once the initial two visits pass without a catch, the physical
clock breaks precisely on the first later data arrival. One row
requires all three attempts on consecutive visits. -/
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

theorem afterTwo (h : Rest x (site n)) (e : ∀ i<2,¬doubleLow x (site n) i) :
    Column.detects x ↔ ∃ i≥2,data x (site n) i := by
  rw [Column.equivalence h.ready.armed,h.exact]
  constructor
  · rintro ⟨i,p⟩
    exact ⟨i,Nat.le_of_not_lt (fun l => e i l p),p.2⟩
  rintro ⟨i,l,p⟩
  obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm] at r
  subst i
  apply Classical.byContradiction
  intro q
  exact q ⟨j+2,unavoidable h (fun i _ b => q ⟨i,b⟩) p,p⟩

theorem nextData (h : Rest x (site n)) (e : ∀ i<2,¬doubleLow x (site n) i)
    (l : 2≤k) (p : data x (site n) k)
    (q : ∀ i,2≤i → i<k → ¬data x (site n) i) :
    firstDouble x (site n) k ∧
    Port.firstPulse x (site n) (11*k+9) ∧
    first x (11*k+40+26*n) ∧
    Column.Heartbeat.breaks x (11*k+39+26*n) := by
  have u : ∀ i<k,¬doubleLow x (site n) i := by
    intro i hi b
    by_cases z : i<2
    · exact e i z b
    exact q i (by omega) hi b.2
  have a : firstDouble x (site n) k := by
    obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_comm] at r
    subst k
    exact ⟨⟨unavoidable h u p,p⟩,u⟩
  have b := (h.time (11*k+40+26*n)).mpr ⟨k,a,rfl⟩
  refine ⟨a,h.start a,b,?_⟩
  rw [Column.Heartbeat.first_miss h.ready.armed,show 11*k+39+26*n+1=11*k+40+26*n by omega]
  exact b

def sharp (n : Nat) := Rounds.install n 0x21e78

theorem consecutive (n : Nat) :
    let x := sharp n
    let a := site n
    Rest x a ∧ arrival (run x 9) a ∧ Rest (run x 11) a ∧
    arrival (run x 20) a ∧ Rest (run x 22) a ∧
    arrival (run x 31) a ∧ Port.firstPulse x a 31 ∧
    Column.Heartbeat.breaks x (61+26*n) := by
  have v : Top (sharp n) (site n) 0x21e78 := Rounds.initial n _
  have w : Armed (sharp n) (site n) := Rounds.armed n (by decide)
  have s : scan g (fun _ => false) 0 3 0x21e78=true := by decide +kernel
  have h := checked w v s
  have r : Rest (sharp n) (site n) := (h 0 (by decide)).1
  have p : ∀ i<2,¬doubleLow (sharp n) (site n) i := by
    intro i l m
    have z := (h i (by omega)).2.1.symm.trans m.1
    rw [g,decide_eq_true (by omega)] at z
    contradiction
  have q := nextData (k:=2) r p (by decide) (h 2 (by decide)).2.2
    (fun _ _ l => by omega)
  have u : Port.firstPulse (sharp n) (site n) 31 := q.2.1
  refine ⟨r,?_,(h 1 (by decide)).1,?_,(h 2 (by decide)).1,
    ⟨u.1.1,u.1.2.2⟩,u,q.2.2.2⟩
  · exact ⟨(r.phase (t:=9) (fun i l => p i (by omega))).mpr (by decide),(h 0 (by decide)).2.2⟩
  exact ⟨(r.phase (t:=20) (fun i l => p i (by omega))).mpr (by decide),(h 1 (by decide)).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

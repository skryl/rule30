import Rule30.TagRelayApexWireRead
import Rule30.TagRelayApexStampTable

/-! A literal detector on a single row, valid even in the presence of
arbitrary pin substitutions. Freeze the history through the observed
tick, cancel only subsequent interventions, and use the resulting
ordinary cone to force a legitimate visit. Its triggering packet has
already been consumed. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Imprint
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
set_option Elab.async false

def keep (e : Edits) (t : Nat) : Edits :=
  fun n => if Retry.tick n≤t then e n else none

theorem agree (x : Row) (e f : Edits) (n : Nat)
    (h : ∀i,i<n → e i=f i) : Serial.frame x e n=Serial.frame x f n := by
  induction n with
  | zero => rw [Serial.frame,Serial.frame]
  | succ n ih =>
    have v := ih (by intro i l;exact h i (by omega))
    rw [Serial.frame,Serial.frame,v,h n (by omega)]

theorem kept (x : Row) (e : Edits) (t n : Nat) (l : 541959*n≤t) :
    Serial.frame x (keep e t) n=Serial.frame x e n :=
  agree x _ _ n (fun _ _ => if_pos (by unfold Retry.tick;omega))

theorem history (x : Row) (e : Edits) (t : Nat) :
    trace x (keep e t) t=trace x e t := by
  have p := kept x e t
  by_cases a : t%541959<440031
  · have m (f : Edits) := before x f (t/541959) _ a
    have u := m (keep e t)
    have v := m e
    rw [show 541959*(t/541959)+t%541959=t by omega] at u v
    rw [u,v,p _ (by omega)]
  have m (f : Edits) := suffix x f (t/541959) (t%541959-440031) (by omega)
  have u := m (keep e t)
  have v := m e
  rw [show Retry.tick (t/541959)+(t%541959-440031)=t by unfold Retry.tick;omega] at u v
  rw [u,v,p _ (by omega),show keep e t (t/541959)=e (t/541959) from
    if_pos (by unfold Retry.tick;omega)]

theorem restart (x : Row) (e : Edits) (t j : Nat) :
    trace x (keep e t) (t+j)=run (trace x e t) j := by
  rw [later _ _ _ (by intro n h;exact if_neg (by omega)),history]

theorem implies {r : Nat → Row} {t : Nat} (m : Stamp.detector.fires (r t))
    (h : ∀j,r (t+j)=run (r t) j) :
    test r true (t+2109) := by
  intro j l _
  rw [Nat.add_assoc,h]
  exact Stamp.forces m (show 2109+j+884≤Stamp.aperture Beacon.Long.count by
    change 2109+j+884≤149961
    omega)

variable {x : Row} {b : Bool}

theorem marked (g : Prepared x b) (e : Edits) (n : Nat) :
    Stamp.detector.fires (trace x e (541959*n)) ↔ label (state b e n)=5 := by
  have z := powered g e n
  rw [←Nat.add_zero (541959*n),before _ _ _ _ (by decide),run]
  constructor
  · intro m
    have u := Stamp.forces m (t:=2115) (by decide)
    rw [Beacon.hears (r:=Cross.reader) (n:=43662) (y:=west (table n) (tape (n+1)))
      z (by decide) (by decide)] at u
    by_cases h : label (state b e n)=5
    · exact h
    rw [Fixed.tone,if_neg (by simp [h])] at u
    exact False.elim ((by decide +kernel : Fixed.baseline 2115≠Fixed.tone 5 2115) u)
  intro h
  rw [h] at z
  exact Stamp.present (r:=Cross.reader) (n:=43662) (y:=west (table n) (tape (n+1)))
    z (by decide)

theorem exact (g : Prepared x b) (e : Edits) (t : Nat) :
    Stamp.detector.fires (trace x e t) ↔ test (trace x e) true (t+2109) := by
  have a (n : Nat) : Stamp.detector.fires (trace x e (541959*n)) ↔
      test (trace x e) true (541959*n+2109) := by
    rw [marked g,slot g _ _ _ (by decide)]
    simp
  constructor
  · intro m
    have v := implies (r:=trace x (keep e t)) (t:=t) (by rw [history];exact m)
      (by intro j;rw [restart,history])
    obtain ⟨k,p,_⟩ := (detects g _ _ _).mp v
    rw [show t=541959*(5*k+9) by unfold date at p;omega] at m ⊢
    exact (a _).mp m
  intro v
  obtain ⟨k,p,_⟩ := (detects g _ _ _).mp v
  rw [show t=541959*(5*k+9) by unfold date at p;omega] at v ⊢
  exact (a _).mpr v

end Rule30.TagRelay.Apex.Pin.Lamp.Imprint

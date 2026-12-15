import Rule30.CompassBellApertureSevenSoundPortClashEdit

/-! A causal test of the computed bit at site 7, three ticks
after a pair. Check all eight possible three-bit continuations.
On an early or equal contact it admits a report. On a mismatch
it blocks the scheduled report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def tap (x : Row) := Sentry.flip x 7
def quietFor (x : Row) (d : Nat) := ∀u≤d,¬Sound.alarmBit.fires (run x u)

def gateBits (a b : Bool) :=
  if a then (if b then 0x119646 else 0x1bdc86)
  else if b then 0x1195a6 else 0x1bdee6

variable {x : Row} {a b : Bool} {m n j k p w : Nat}

private def num (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat

private theorem three (x : Row) :
    ∃u : Fin 8,Has x (1+↑(21:Nat)) 3 u.val := by
  have d : ∀a b c : Bool,num a b c<8 ∧ (num a b c).testBit 0=a ∧
      (num a b c).testBit 1=b ∧ (num a b c).testBit 2=c := by decide +kernel
  obtain ⟨e,f,g,h⟩ := d (x 22) (x 23) (x 24)
  refine ⟨⟨_,e⟩,?_⟩
  intro i hi
  match i with
  | 0 => exact f
  | 1 => exact g
  | 2 => exact h
  | _+3 => omega

theorem Cap.beat (h : Cap x 11 24 (bits a b)) :
    Cap (run x 3) 1 21 (gateBits a b) := by
  have z := (h.step (q:=3) (d:=21) (z:=gateBits a b) (by decide)
    (by cases a <;> cases b <;> decide +kernel)).2
  exact ⟨z.low.phase (by decide),z.high⟩

theorem Cap.flipSeven (h : Cap x p k w) :
    Cap (tap x) p k (w ^^^ 0x40) := by
  refine ⟨?_,Clash.edited h.high 6⟩
  intro i
  rw [tap,Sentry.flip,Tower.trial,if_neg (by omega),h.low]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem openCase :
    ∀v : Bool,∀i : Fin 8,inspect (fun _ z=>z%2^1==1) 23 1
      (Plan.Packed.join 1 21 (gateBits v v ^^^ 0x40) i.val)=true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem closeCase :
    ∀v : Bool,∀i : Fin 8,inspect (fun _ z=>z%2^0==0) 24 1
      (Plan.Packed.join 1 21 (gateBits v (!v) ^^^ 0x40) i.val)=true := by decide +kernel

theorem Cap.open (h : Cap x 1 21 (gateBits a a)) : Report (tap x) 24 := by
  obtain ⟨i,s⟩ := three (tap x)
  have d : Cap (tap x) 1 24 (Plan.Packed.join 1 21 (gateBits a a ^^^ 0x40) i.val) :=
    ⟨h.flipSeven.low,h.flipSeven.high.append s⟩
  obtain ⟨q,r⟩ := d.step (d:=1) (q:=23) (z:=1) (by decide) (openCase _ i)
  exact deliver q r.high (by decide)

theorem Cap.mute (h : Cap x 1 21 (gateBits a (!a))) : quietFor (tap x) 24 := by
  obtain ⟨i,s⟩ := three (tap x)
  have d : Cap (tap x) 1 24 (Plan.Packed.join 1 21 (gateBits a (!a) ^^^ 0x40) i.val) :=
    ⟨h.flipSeven.low,h.flipSeven.high.append s⟩
  have q := (d.step (d:=0) (q:=24) (z:=0) (by decide) (closeCase _ i)).1
  intro u l
  rcases Nat.eq_or_lt_of_le l with rfl | g
  · exact Sound.silent q.2
  exact Sound.silent (q.1 _ g).1

theorem Cap.lock (h : Cap x 1 21 (gateBits true false)) : ¬Sound.alarmBit.eventually (tap x) := by
  have g : Locked (tap x) 0 1 :=
    ⟨h.flipSeven.low,0x4c6,by decide,h.flipSeven.high.replace (by decide) (by decide +kernel)⟩
  rintro ⟨t,v⟩
  exact Sound.silent (Stride.lockMore (u:=1+t) g t rfl).1 v

theorem earlier (l : j<n) : Cap (run (Meet.east n) (date j)) 11 24 (bits false false) := by
  have v := frame (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.ne_of_lt l)] at v
  exact ⟨(Meet.steady (n:=n) (t:=date j) (by unfold date Meet.contact;omega)).phase
    (by unfold date;omega),v⟩

theorem eastern (n : Nat) : Cap (run (Meet.east n) (date n)) 11 24 (bits false true) := by
  have v := frame (Nat.le_refl n)
  rw [decide_eq_true rfl] at v
  exact ⟨(Meet.steady (n:=n) (t:=date n) (by unfold date Meet.contact;omega)).phase
    (by unfold date;omega),v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash

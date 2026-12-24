import Rule30.QueueDialChasePhysical

/-! An alternate timing primitive. At a previously selected ray,
return of the inclusive strip to the tick-one template supplies
the next search and echo dates. This requires a growing strip in
addition to the moving two-cell probe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def cycles (old : Bool) : Nat := if old then 4 else 8

/-- A full wait, expressed in positive returns of one fixed strip.
The old contact and its answer determine the entire timing test. -/
def returns (q : Fast.Clock) (a : Int) (old : Bool) (x : Row) (d : Nat) :=
  Cursor.beats q.d a x q.x (cycles old) d

def timed (q : Fast.Clock) (a : Int) (old : Bool)
    (z : Nat) (x : Row) (c : Bool) (next : Nat) :=
  ∃u d i,returns q a old x u ∧ returns q a old (frame x u) d ∧
    hit z (frame x u) (2*d) i ∧ i<2*d ∧
    c=echo z i (frame x (u+d)) ∧ next=z+i/2

theorem periodFactor (r : Nat) (b : Bool) :
    2^(rank r b+1) * cycles b=2^(r+3)*4 := by
  cases b
  · change 2^(r+2)*8=2^(r+3)*4
    rw [show r+3=r+2+1 from rfl,Nat.pow_succ _ (r+2)];omega
  rfl

theorem divides (r : Nat) (b : Bool) :
    2^(rank r b+1) ∣ (2:Nat)^(r+3) := by
  cases b
  · change 2^(r+2) ∣ (2:Nat)^(r+3)
    exact ⟨2,Nat.pow_succ _ (r+2)⟩
  exact Nat.dvd_refl _

theorem duration (q : Fast.Clock) (unit : q.P=1) (r : Nat) (b : Bool)
    (s d : Nat) (l : 2^(r+3) ∣ s) :
    returns q (q.tap (rank r b)) b (q.row s) d ↔ d=2^(r+3)*4 := by
  rw [returns,Cursor.pulses q unit _ _ _ _ (Nat.dvd_trans (divides r b) l),periodFactor]

theorem timer (q : Fast.Clock) (unit : q.P=1) (r : Nat) (b : Bool)
    (s z : Nat) (l : 2^(r+3) ∣ s) (c : Bool) (next : Nat) :
    timed q (q.tap (rank r b)) b z (q.row s) c next ↔
      read (2^(r+3)) z (q.row s) c next := by
  let h := 2^(r+3)
  have f : 2^(r+3) ∣ s+h*4 := Nat.dvd_add l (Nat.dvd_mul_right _ 4)
  have g : 2*(h*4)=8*h := by omega
  have y : h*4+h*4=h*8 := by omega
  constructor
  · rintro ⟨u,d,i,e,k,t,m,n,r'⟩
    have h₁ : u=h*4 := (duration q unit _ _ _ _ l).mp e
    subst u
    rw [Gong.relative q unit] at k
    have h₂ : d=h*4 := (duration q unit _ _ _ _ f).mp k
    subst d
    rw [g] at t m
    rw [y] at n
    exact ⟨i,t,m,n,r'⟩
  rintro ⟨i,t,m,n,r'⟩
  exact ⟨h*4,h*4,i,(duration q unit _ _ _ _ l).mpr rfl,
    by rw [Gong.relative q unit];exact (duration q unit _ _ _ _ f).mpr rfl,
    by rw [g];exact t,by rw [g];exact m,by rw [y];exact n,r'⟩

variable (p : CTS.Program) (w : Word)

def contact (n i : Nat) :=
  hit (base p w n) (frame ((Bearing.code p).row w) (scan p w n)) (8*Gauge.front p w n) i ∧
    i<8*Gauge.front p w n

theorem found (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    ∃i,contact p w n i := by
  have a := (listen p w n b v e b _).mpr ⟨rfl,rfl⟩
  rw [Gauge.physical,read,←Ruler.add] at a
  obtain ⟨i,g,l,_⟩ := a
  exact ⟨i,g,l⟩

theorem lock (n i : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (t : contact p w n i) :
    ray (base p w n) i=(unitClock p w).tap (rank (Gauge.rank p w n) b) := by
  let j := Cursor.initial p w+3*n
  have u := Cursor.starts p w
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  have l : Bearing.level p w≤j+1 := by unfold j;omega
  have z := safe p w n b
  obtain ⟨g,m⟩ := t
  rw [scan,Ruler.add,←Gauge.physical,Gauge.member,Gauge.age,Gauge.front,e,r] at g
  rw [r] at z ⊢
  have k := four p w j l b v
  have h := (reached k z _ _).mp g
  rw [Gauge.front,r] at m
  have t' : i=depth p w (rank (j+1) b)-2*base p w n := by
    change i=min _ (depth p w (rank (j+1) b)-2*base p w n) at h
    omega
  have a := k.1
  rw [t']
  exact (address _ _ (by omega) z).1

/-- The physical position selected on one command suffices to
time the comparisons of the next. The entire moving strip up to
the cap remains necessary for this particular timer. -/
theorem follow (n i : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (t : contact p w n i) (c : Bool) (next : Nat) :
    let x := frame ((Bearing.code p).row w) (1+Gauge.age p w (n+1))
    timed (unitClock p w) (ray (base p w n) i) b (base p w (n+1)) x c next ↔
      read (Gauge.front p w (n+1)) (base p w (n+1)) x c next := by
  intro x
  have r : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
  unfold x
  rw [lock p w n i b v e t,←Gauge.physical,Gauge.member,Gauge.front,Gauge.age,r]
  exact timer _ rfl _ _ _ _ (Nat.dvd_mul_right _ _) _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase

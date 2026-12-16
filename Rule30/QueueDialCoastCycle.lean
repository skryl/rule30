import Rule30.QueueDialCoastSignal

/-! A quadratic phase shift reserves the same search budget for either head value. No postponed interval or elapsed age is needed as input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
open Gauge (laps measured push grow)

def boot (scale : Nat) (w : Word) (t h r : Nat) (i : Int) :=
  ∃u d,laps scale scale u ∧ Gauge.boot scale w d h r ∧ t=u+d ∧ i= -1

def move (h r : Nat) (i : Int) (x : Row) (rule : Word) (t h' r' : Nat) (i' : Int) :=
  h≠r ∧ ∃k b s u d,test x i h k b ∧ laps h (63*h) s ∧ laps h (10-2*b.toNat) u ∧
    push r (if b then rule else []) d r' ∧ t=s+(u+d) ∧ h'=grow h ∧ i'=i-↑k

theorem margin (h s : Nat) : laps h (63*h) s ↔ s=extra h := by
  rw [measured,extra,Nat.mul_left_comm]

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem setup (t h r : Nat) (i : Int) :
    boot (Gauge.scale p w) w t h r i ↔
      t=age p w 0 ∧ h=H p w 0 ∧ r=W p w 0 ∧ i=entry p w 0 := by
  have y (d : Nat) : Gauge.boot (Gauge.scale p w) w d h r ↔
      d=Gauge.age p w 0 ∧ h=H p w 0 ∧ r=W p w 0 :=
    Gauge.loaded _ _ _ _ _
  have g : Gauge.scale p w=H p w 0 := rfl
  rw [boot,age,entry,Nat.add_comm (Gauge.age p w 0)]
  constructor
  · rintro ⟨u,d,l,e,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (y d).mp e
    rw [(measured ..).mp l,g];exact ⟨rfl,rfl,rfl,rfl⟩
  rintro ⟨a,rfl,rfl,rfl⟩
  exact ⟨_,_,(measured ..).mpr rfl,(y _).mpr ⟨rfl,rfl,rfl⟩,a,rfl⟩

variable (live : flow p w n≠[])
include live

theorem conversion (rule : Word) (t h r : Nat) (i : Int) :
    move (H p w n) (W p w n) (entry p w n) (current p w n) rule t h r i ↔
      ∃e,Gauge.move (H p w n) (W p w n) (frame (root p w) (Gauge.age p w n)) rule e h r ∧
        t=extra (H p w n)+e ∧ i=key p w n := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  constructor
  · rintro ⟨f,k,c,s,u,d,l,a,e,g,z,m,o⟩
    obtain ⟨rfl,rfl⟩ := (found p w n b v y ..).mp l
    rw [(margin ..).mp a] at z
    exact ⟨u+d,⟨f,c,u,d,(Gauge.chosen ..).mpr ⟨(Gauge.listen p w n c v y c).mpr rfl,
      (measured ..).mp e⟩,g,rfl,m⟩,z,o.trans (stop p w n)⟩
  rintro ⟨_,⟨f,c,u,d,l,g,rfl,m⟩,a,rfl⟩
  obtain ⟨s,r⟩ := (Gauge.chosen ..).mp l
  have e := (Gauge.listen p w n b v y c).mp s
  exact ⟨f,_,c,_,u,d,(found p w n b v y ..).mpr ⟨rfl,e⟩,(margin ..).mpr rfl,
    (measured ..).mpr r,g,a,m,(stop p w n).symm⟩

theorem advanced (t h r : Nat) (i : Int) :
    move (H p w n) (W p w n) (entry p w n) (current p w n)
        (p.rules (Cursor.slot p n)) t h r i ↔
    age p w n+t=age p w (n+1) ∧ h=H p w (n+1) ∧ r=W p w (n+1) ∧ i=entry p w (n+1) := by
  have f (d : Nat) :
      Gauge.move (H p w n) (W p w n) (frame (root p w) (Gauge.age p w n))
        (p.rules (Cursor.slot p n)) d h r ↔
        Gauge.age p w n+d=Gauge.age p w (n+1) ∧ h=H p w (n+1) ∧ r=W p w (n+1) := by
    cases y : flow p w n with
    | nil => exact False.elim (live y)
    | cons b v =>
      have g : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
      simp only [Gauge.member,Gauge.age,Gauge.front,Gauge.rear,y,g,ForwardLoom.Spur.Walker.symbols p w n b v y]
      exact Gauge.moved p w _ (Nat.le_add_right ..) n b v d h r
  have l : Gauge.age p w n<Gauge.age p w (n+1) := Gong.rises p (Bearing.level p w) w n live
  have d := add p w n
  rw [conversion p w n live,age,age,entry]
  constructor
  · rintro ⟨e,g,a,rfl⟩
    obtain ⟨z,rfl,rfl⟩ := (f e).mp g
    exact ⟨by omega,rfl,rfl,rfl⟩
  rintro ⟨a,rfl,rfl,rfl⟩
  obtain ⟨u,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  exact ⟨u,(f u).mpr ⟨g.symm,rfl,rfl⟩,by omega,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast

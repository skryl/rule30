import Rule30.QueueDialGlideSearch

/-! The phase pulse advances by one public block gap per candidate. Only a detected change adds the delays for consuming and writing symbols. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

open Gauge (laps measured push grow)
def boot (z scale : Nat) (w : Word) (t h r : Nat) :=
  ∃u,Gauge.boot scale w u h r ∧ t=block z 1+1+u

def move (x : Nat → Bool) (t h r : Nat) (rule : Word) (t' h' r' : Nat) :=
  h≠r ∧ ∃k b u d,test x t h k b ∧ laps h (10-2*b.toNat) u ∧
    push r (if b then rule else []) d r' ∧ t'=hop (next t k)+(u+d) ∧ h'=grow h

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem setup (t h r : Nat) :
    boot (pad p w) (Gauge.scale p w) w t h r ↔
      t=stamp p w 0 ∧ h=H p w 0 ∧ r=W p w 0 := by
  have f (u : Nat) : Gauge.boot (Gauge.scale p w) w u h r ↔
      u=Gauge.age p w 0 ∧ h=H p w 0 ∧ r=W p w 0 := Gauge.loaded _ _ _ _ _
  constructor
  · rintro ⟨u,g,z⟩
    obtain ⟨rfl,rfl,rfl⟩ := (f u).mp g
    exact ⟨z,rfl,rfl⟩
  rintro ⟨a,rfl,rfl⟩
  exact ⟨_,(f _).mpr ⟨rfl,rfl,rfl⟩,a⟩

theorem room (k : Nat) :
    next (stamp p w n) k+H p w n*6<next (stamp p w n) (k+1) := by
  have l : n<entry p w n+k := Nat.lt_of_lt_of_le (deep ..) (Nat.le_add_right ..)
  rw [next,along,carry p w n _ l]
  exact Nat.lt_of_lt_of_le (inside p w n _ l) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

theorem transition :
    hop (next (stamp p w n) (skips p w n))=mark p w n (entry p w (n+1)) := by
  rw [arrived,carry _ _ _ _ (Nat.lt_of_lt_of_le (deep ..) (ahead ..)),entry]

variable (live : flow p w n≠[])
include live

theorem conversion (rule : Word) (t h r : Nat) :
    move (stream p w) (stamp p w n) (H p w n) (W p w n) rule t h r ↔
      ∃e,Gauge.move (H p w n) (W p w n) (frame (root p w) (Gauge.age p w n)) rule e h r ∧
        t=mark p w n (entry p w (n+1))+e := by
  obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  constructor
  · rintro ⟨f,k,c,u,d,l,e,g,z,m⟩
    obtain ⟨a,rfl⟩ := (found p w n b v y ..).mp l
    rw [a,transition] at z
    exact ⟨u+d,⟨f,c,u,d,(Gauge.chosen ..).mpr ⟨(Gauge.listen p w n c v y c).mpr rfl,
      (measured ..).mp e⟩,g,rfl,m⟩,z⟩
  rintro ⟨_,⟨f,c,u,d,l,g,rfl,m⟩,a⟩
  obtain ⟨s,r⟩ := (Gauge.chosen ..).mp l
  have e := (Gauge.listen p w n b v y c).mp s
  exact ⟨f,_,c,u,d,(found p w n b v y ..).mpr ⟨rfl,e⟩,(measured ..).mpr r,g,
    by rw [transition];exact a,m⟩

theorem advanced (t h r : Nat) :
    move (stream p w) (stamp p w n) (H p w n) (W p w n)
        (p.rules (Cursor.slot p n)) t h r ↔
    t=stamp p w (n+1) ∧ h=H p w (n+1) ∧ r=W p w (n+1) := by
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
  rw [conversion p w n live,stamp,mark,mark]
  constructor
  · rintro ⟨e,g,a⟩
    obtain ⟨z,rfl,rfl⟩ := (f e).mp g
    exact ⟨by omega,rfl,rfl⟩
  rintro ⟨a,rfl,rfl⟩
  obtain ⟨u,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  exact ⟨u,(f u).mpr ⟨g.symm,rfl,rfl⟩,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide

import Rule30.QueueDialSwingWest

/-! A temporary signed marker moving at unit speed. Its reversal adjusts for the unknown phase of the first template return. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (agrees seek first beats)
local notation "unitClock" => Portico.unit
def walk (delta start : Int) : Nat → Int
  | 0 => start
  | n+1 => walk delta start n+delta

def marker (u v : Nat) := walk (-1) (walk 1 0 u) v

def home (i : Int) (t : Nat) :=
  walk 1 i t=0 ∧ ∀s<t,walk 1 i s≠0

theorem moves (delta start : Int) (n : Nat) : walk delta start n=start+↑n*delta := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp [walk,ih,Int.add_mul,Int.add_assoc]

theorem offset (u v : Nat) : marker u v=(u:Int)-v := by
  simp [marker,moves];omega

theorem clear (u v t : Nat) : home (marker u v) t ↔ u+t=v := by
  rw [home,offset]
  simp only [moves,Int.mul_one]
  exact ⟨fun h => by omega,fun h => ⟨by omega,fun s f => by omega⟩⟩

def write (cap r : Int) (x base : Row) (b : Bool) (t : Nat) (i : Int) :=
  ∃u v w s e k,crossings cap r x base u v w s ∧ bearing cap x base u v w s i ∧
    beats cap r (frame x (u+v+w+s)) base (2*b.toNat) e ∧ home (marker u v) k ∧ t=u+v+w+s+e+k

variable (q : Clock) (z : q.P=1) (d a : Nat)
include z

theorem ending (u : Nat) (h : P d∣a+u) (b : Bool) (e : Nat) :
    beats q.d (q.tap d) (frame (q.row a) (u+P d+P d+P d)) q.x (2*b.toNat) e ↔
      e=P d*(2*b.toNat) := by
  rw [Gong.relative q z]
  apply Cursor.pulses q z
  change P d∣_
  rw [←Nat.add_assoc a,←Nat.add_assoc a,←Nat.add_assoc a]
  exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_add h (Nat.dvd_refl _)) (Nat.dvd_refl _)) (Nat.dvd_refl _)

theorem written (h : a≤2*P d) (b : Bool) (t : Nat) (i : Int) :
    write q.d (q.tap d) (q.row a) q.x b t i ↔ t=P d*(4+2*b.toNat) ∧ i=q.tap (d+3) := by
  rw [Nat.mul_add]
  constructor
  · rintro ⟨u,v,w,s,e,k,l,r,y,f,g⟩
    obtain ⟨x,rfl,rfl,rfl⟩ := (series q z d a ..).mp l
    rw [point q d z _ h _ _ x] at r
    rw [clear] at f
    rw [(ending q z d a _ x.2.2 ..).mp y] at g
    exact ⟨by omega,r⟩
  rintro ⟨e,rfl⟩
  obtain ⟨u,l⟩ := start d a h
  refine ⟨u,_,_,_,_,P d-u,(series q z d a ..).mpr ⟨l,rfl,rfl,rfl⟩,
    (point q d z _ h _ _ l).mpr rfl,(ending q z d a _ l.2.2 ..).mpr rfl,
    (clear ..).mpr (by omega),by omega⟩

theorem agreesWrite (h : a≤2*P d) (b : Bool) (t : Nat) (i : Int) :
    write q.d (q.tap d) (q.row a) q.x b t i ↔
      Cursor.write q.d (q.tap d) (q.row a) b t i := by
  rw [written q z d a h,Cursor.written q z];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing

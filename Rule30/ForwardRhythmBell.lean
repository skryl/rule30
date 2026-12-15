import Rule30.ForwardRhythmPrime

/-!
The rear clock uses the positions left by setup. It runs a short
leg, then a sequence of full legs. On the last leg the outgoing
walker runs eight times faster. Its new position supplies the next
clock without any reset or relaunch.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data panel)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level scale)
open ForwardEdge (Port At)
open ForwardLocal (now total rate)

inductive Bell (d : Nat) (x : Int) : Nat → Nat → Int → Prop
  | small {u y} : Race d 128 128 x u y → Bell d x 0 u y
  | more {j u v y z} : Bell d x j u y → Race d 64 64 y v z → Bell d x (j+1) (u+v) z

structure Edge where
  port : Port
  mode : Bool
  stored : Int

def factor (b : Bool) := if b then 92 else 84
def rise (b : Bool) := if b then 5 else 6
def depart (b : Bool) := if b then 74 else 66

structure Track (p : Program) (O n : Nat) (w : Word) (z : Edge) : Prop where
  placed : At p O z.port (level n w+2) (factor z.mode*scale n w)
  clock : z.stored=size (data p).length (scale n w)

def Signal (d : Nat) (z : Edge) (j t : Nat) :=
  ∃ u y, Bell d z.stored (rise z.mode+j) u y ∧ now d z.port.pose+budget d u=t

variable {p : Program} {d O n j u v t s : Nat} {x y b : Int} {z : Edge} {w : Word}

theorem Bell.unique (h : Bell d x j u y) (g : Bell d x j v b) : u=v ∧ y=b := by
  induction h generalizing v b with
  | small f => cases g with | small g => exact f.unique g
  | more _ f ih =>
    cases g with
    | more m g =>
      obtain ⟨rfl,rfl⟩ := ih m
      obtain ⟨rfl,rfl⟩ := f.unique g
      exact ⟨rfl,rfl⟩

theorem Signal.unique (h : Signal d z j t) (g : Signal d z j s) : t=s := by
  obtain ⟨_,_,i,rfl⟩ := h
  obtain ⟨_,_,k,rfl⟩ := g
  rw [(i.unique k).1]

theorem bell (d q j : Nat) : Bell d (size d q) j ((4+8*j)*q) (size d q) := by
  induction j with
  | zero =>
    have h : size d q=128*budget d (4*q) := by rw [size,rate];omega
    rw [h]
    exact .small (race _ _ _ _ (by decide))
  | succ j ih =>
    rw [show (4+8*(j+1))*q=(4+8*j)*q+8*q by
      rw [show 4+8*(j+1)=4+8*j+8 by omega,Nat.add_mul]]
    refine .more ih ?_
    rw [show size d q=64*budget d (8*q) by rw [size,rate];omega]
    exact race _ _ _ _ (by decide)

theorem amplify (d q : Nat) :
    Race d 64 512 (size d q) (8*q) (size d (8*q)) := by
  rw [show size d q=64*budget d (8*q) by rw [size,rate];omega]
  exact race _ _ _ _ (by decide)

theorem timing (mode : Bool) (q j : Nat) :
    factor mode*q+(4+8*(rise mode+j))*q=(136+8*j)*q := by
  rw [←Nat.add_mul]
  congr 1
  cases mode <;> simp [factor,rise] <;> omega

theorem Track.signal (h : Track p O n w z) (j : Nat) :
    ∃ r, Signal (data p).length z j r ∧
      budget (data p).length O+r=(136+8*j)*budget (data p).length (scale n w)+z.port.pose.lag := by
  refine ⟨_,⟨_,_,h.clock.symm ▸ bell _ (scale n w) (rise z.mode+j),rfl⟩,?_⟩
  rw [←Nat.add_assoc,total,h.placed.date,Nat.add_right_comm,←ForwardDuet.times,timing,rate]

theorem Track.early (h : Track p O n w z) :
    z.port.pose.lag<4*budget (data p).length (scale n w) := by
  have i := h.placed.early
  rw [Nat.pow_add,show 2^2=4 from rfl,Nat.mul_comm _ 4,rate] at i
  exact i

theorem Track.position (h : Track p O n w z) :
    ForwardEdge.ray z.port=(panel p).tap (level n w+2) := h.placed.position

theorem Track.pop {c : Bool} (h : Track p O n (c::w) z) : Track p O (n+1) w z := by
  cases h with
  | mk m g =>
    unfold scale at m g
    rw [ForwardBounce.level_pop] at m g
    exact ⟨m,g⟩

end Rule30.ForwardRhythm

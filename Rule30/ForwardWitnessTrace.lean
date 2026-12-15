import Rule30.ForwardWitnessWrite

/-!
Describe both current readings at each physical tick. Search is
westward and every other tick follows the same two rays east,
including during all writes. The numerical indices describe a
trajectory. They do not enter the alarm.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardBounce (Desk coast)
open ForwardRhythm (State Hit Read changed width unit)
open ForwardLocal (now)
open ForwardBeat (raw)
open ForwardDelay (view)

def walk (x : Desk) (e : Hit) := e.port.pose.lag-x.lag

def across (d : Nat) (x : Desk) (e : Hit) := walk x e+budget d e.long
def finish (d : Nat) (x : Desk) (e : Hit) := across d x e+budget d e.short

def after (d : Nat) (m : Mode) (e : Hit) :=
  if changed d e.port e.long then turn m else Mode.low

def beacon (d : Nat) (m : Mode) (x : Desk) (i : Int) (e : Hit) (t : Nat) : Int :=
  if t≤walk x e then b (hold m t) i
  else if t≤across d x e then longB (hold m (walk x e)) i (t-walk x e)
  else if t≤finish d x e then shortB e.clock (t-across d x e)
  else b (after d m e) e.clock

def bits (x : Desk) (e : Hit) (t : Nat) :=
  if t≤walk x e then raw ⟨x.time,view x.scene t (-2*t),x.lag+t⟩ 0
  else raw e.port.pose (t-walk x e)

def active (d : Nat) (m : Mode) (s : State) (e : Hit) (t : Nat) :=
  flash (beacon d m s.front s.carry e t) (bits s.front e t)

variable {d n : Nat} {x : Desk} {i : Int} {e : Hit}

theorem elapsed (v : Read d x i e) :
    now d x+finish d x e=now d (e.out d) := by
  have l := v.1.2.count
  have j := v.1.1
  simp only [now,finish,across,walk,Hit.out,coast,j,ForwardDuet.times]
  omega

theorem endpoint (x : Desk) (h : 0<budget d e.long) :
    bits x e (finish d x e)=raw (e.out d) 0 := by
  have l : walk x e<finish d x e := by unfold finish across;omega
  rw [bits,if_neg (by omega),show finish d x e-walk x e=budget d (e.long+e.short) by
    rw [finish,across,ForwardDuet.times];omega]
  simp only [raw,Hit.out,coast,Nat.add_sub_cancel_left,Ruler.origin]

theorem timings (v : Read d x (width d n) e) :
    e.long=8*unit n ∧ e.clock=width d (n+1) ∧
      e.short=(if changed d e.port e.long then 0 else 2*unit n) := by
  obtain ⟨_,_,h,k⟩ := v
  obtain ⟨l,rfl⟩ := h.unique (ForwardRhythm.first d n)
  split at k
  · rename_i p
    rw [if_pos p]
    exact ⟨l,k.2.1,k.1⟩
  rename_i p
  rw [if_neg p]
  obtain ⟨j,r⟩ := k.1.unique (ForwardRhythm.second d n)
  exact ⟨l,r,j⟩

theorem long_pos (v : Read d x (width d n) e) : 0<budget d e.long := by
  rw [(timings v).1]
  have h := positive d n
  have l := (longLength_eq d n).1
  unfold longLength at l
  omega

end Rule30.ForwardWitness

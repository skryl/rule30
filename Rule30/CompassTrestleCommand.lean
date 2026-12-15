import Rule30.CompassTrestleWrite

/-!
The front coasts on the same rays through all appends with its four
markers stationary. The lower bound left by the last read still divides
the new master age. Thus the resumed physical search needs no setup.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Queue (launch)
open Pulse (Word)
open CTS (Program Config)
open ForwardBounce (Desk State Tracks point level date)
open ForwardLocal (System Active probe)
open ForwardSlice (Device device)
open ForwardTandem (item)

def Command (d : Nat) (a : Desk) (v : Bank) (table : Device) (x : State) (u : Bank)
    (y : State) (z : Bank) :=
  ∃ bit b, Read d x.front u (some bit) b z ∧
    Emit d a v (item table x.slot bit) b y.front ∧ y.slot=(x.slot+1)%table.size

variable {d n : Nat} {a b c : Desk} {v u z : Bank} {Ready : Desk → Prop}
  {w r j : Word} {p : Program} {x y : State} {f : Config p} {bit : Bool}

abbrev On (w : Word) (d : Nat) (Ready : Desk → Prop) := Armed (launch 0 w) d Ready

theorem preserve (s : System d w a Ready) (g : level 0 w≤level n r)
    (l : On w d Ready b z) (h : launch 0 w+b.time=date n r)
    (q : ForwardLocal.Emit d a j b c) : On w d Ready c z := by
  induction q generalizing r with
  | done => exact l
  | @put bit j b t c i _ ih =>
    obtain ⟨t',i',h'⟩ := s.write g l.1 h bit
    obtain rfl := i.unique s.fast i'
    have e := ForwardBounce.point_depth true n r
    have f := ForwardBounce.point_depth true n (r++[bit])
    change launch 0 w+b.time=point true n r at h
    change launch 0 w+t=point true n (r++[bit]) at h'
    rw [←h] at e
    rw [←h'] at f
    have k : level 0 w≤level n (r++[bit]) := by rw [ForwardBounce.level_put];omega
    exact ih k (l.move s.fast e (Nat.le_of_lt i.forward) f (ForwardBounce.deeper ..)) h'

theorem coast (s : System d w a Ready) (h : Active w Ready x f)
    (m : ForwardBounce.Read (probe d) x.front (some bit) b) (l : On w d Ready b z)
    (q : ForwardLocal.Emit d a j b c) : On w d Ready c z := by
  obtain ⟨_,r0⟩ := Tracks.read h s.fast.toFollows
  have e := (r0.unique s.fast.toFollows m).1
  obtain ⟨_,t,n,_,k,u⟩ := h
  cases f with
  | mk i tape =>
    dsimp only at e k u
    cases tape with
    | nil => contradiction
    | cons d' r =>
      rw [ForwardBounce.level_pop] at k
      obtain ⟨_,m',_,h'⟩ := s.fast.toFollows.pop (late:=true) (n:=n) (bit:=d') (w:=r) t u
      obtain rfl := (m'.unique s.fast.toFollows m).2
      exact preserve s k l h' q

theorem advance (s : System d w a Ready) (g : On w d Ready a v)
    (h : Active w Ready x f) (l : On w d Ready x.front u)
    (q : Command d a v (device p) x u y z) :
    ForwardLocal.Command d a (device p) x y ∧ On w d Ready y.front z := by
  obtain ⟨bit,b,m,i,e⟩ := q
  obtain ⟨m',l'⟩ := l.read s.fast m
  have i' := (g.emit s.fast).mp i
  exact ⟨⟨bit,b,m',i',e⟩,coast s h m' l' i'⟩

theorem load (s : System d w a Ready) (g : On w d Ready a v)
    (h : Active w Ready x f) (l : On w d Ready x.front u)
    (q : ForwardLocal.Command d a (device p) x y) :
    ∃ z, Command d a v (device p) x u y z ∧ On w d Ready y.front z := by
  obtain ⟨bit,b,m,i,e⟩ := q
  obtain ⟨_,m',l'⟩ := l.loadRead s.fast m
  exact ⟨_,⟨bit,b,m',(g.emit s.fast).mpr i,e⟩,coast s h m l' i⟩

end Rule30.Rotor.Front.Pair.Compass.Trestle

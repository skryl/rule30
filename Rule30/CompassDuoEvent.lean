import Rule30.CompassDuoMotion

/-!
On genuine reads the only candidate is the endpoint of a short
comparison. At a true zero both cells there form 01. The empty
word makes an extra zero, followed by an unchanged stop contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Tracks State Command)
open Queue (budget data)
open ForwardRhythm (Read Hit Active End width unit)
open ForwardBeat (clear raw)
open ForwardLocal (now)
open ForwardWitness (bits)
open ForwardSlice (device)
open Pulse (Word)
open CTS (Config Program halted)

def Event (d : Nat) (m : Bool) (s : State) :=
  ∃ e t, Read d s.pair s.clock e ∧ 0<t ∧ t≤length d s.pair e ∧
    flash d (front d m s.pair s.clock e t) (bits s.pair e t)

def Connect (d : Nat) (m : Bool) (s t : State) (e : Hit) :=
  let endTime := now d s.pair+length d s.pair e
  let x := reset e (front d m s.pair s.clock e (length d s.pair e))
  let y := entry (atEnd e) t.clock
  (endTime=now d t.pair ∧ x=y) ∨
    (endTime≤now d t.pair ∧ Path d x (now d t.pair-endTime) y)

variable {p : Program} {O n d : Nat} {e : Hit} {a : ForwardBounce.Desk}
  {s t : State} {m : Bool} {i : Int} {w : Word} {c : Config p}

theorem connect (h : Tracks O s c) (v : Read (data p).length s.pair s.clock e)
    (u : Command (data p).length (device p) s t) (m : Bool) :
    Connect (data p).length m s t e := by
  obtain ⟨b,x,j⟩ := carried h v u
  obtain ⟨_,_,_,_,_,f⟩ := h
  rw [f.clock] at v
  unfold Connect
  dsimp only
  have k := ForwardWitness.elapsed v
  rw [f.clock,final v]
  unfold length
  rw [k]
  split at j
  · exact .inl ⟨by rw [j.1],by rw [j.2]⟩
  have r : atEnd e=true := by simp [atEnd,x,j.1]
  rw [r]
  exact .inr j.2

theorem event (v : Read d s.pair s.clock e) (h : s.clock=width d n) :
    Event d m s ↔ 0<e.short ∧ raw (e.out d) 0≠clear := by
  have y := v
  rw [h] at y
  have p := ForwardWitness.long_pos y
  constructor
  · rintro ⟨_,t,i,j,k,l,q⟩
    obtain rfl := v.unique i
    rw [h] at l
    obtain ⟨rfl,z⟩ := (double y m j k).mp l
    rw [length,ForwardWitness.endpoint _ p] at q
    exact ⟨z,q⟩
  rintro ⟨z,q⟩
  have g : 0<length d s.pair e := by
    unfold length ForwardWitness.finish ForwardWitness.across
    omega
  refine ⟨e,_,v,g,Nat.le_refl _,?_,?_⟩
  · rw [h]
    exact (double y m g (Nat.le_refl _)).mpr ⟨rfl,z⟩
  rw [length,ForwardWitness.endpoint _ p]
  exact q

theorem zero (h : Active p O false n (false::w) a i)
    (v : Read (data p).length a i e) : raw (e.out (data p).length) 0=clear := by
  obtain ⟨_,u,_,_,k,g⟩ := h.pop
  obtain rfl := v.unique u
  have l : ForwardBounce.depth n (false::w)+2≤ForwardBounce.depth (n+1) w := by
    change 3*n+1+2≤_
    unfold ForwardBounce.depth
    split <;> omega
  have r := ForwardBeat.openPair p (ForwardRhythm.point_level false (n+1) w)
    (e.out (data p).length).lag (ForwardWitness.gap k l)
  obtain ⟨_,_,_,y⟩ := g.ready
  rw [raw,Ruler.origin,y,ForwardEdge.film,g.date]
  exact Prod.ext r.1 r.2

theorem terminal (h : End p O false n a i) (v : Read (data p).length a i e) :
    0<e.short ∧ raw (e.out (data p).length) 0≠clear := by
  obtain ⟨_,u,_,j,l,k,_⟩ := h.stop
  obtain rfl := v.unique u
  have g : ForwardBounce.AtLevel (ForwardRhythm.last false n+(e.long+e.short)) (3*n+2) := by
    refine ⟨11,?_⟩
    rw [j,l,ForwardRhythm.last,ForwardRhythm.eight,unit,Nat.pow_add 2 (3*n) 2]
    change 12*2^(3*n)+(8*(8*2^(3*n))+2*(8*2^(3*n)))=_
    omega
  exact ⟨by rw [l];exact Nat.mul_pos (by decide) (Nat.two_pow_pos _),
    ForwardBeat.struck (ForwardRhythm.freeze k _ g)⟩

theorem silent (a : Tracks O s c) (g : ¬halted c) (m : Bool) :
    ¬Event (data p).length m s := by
  obtain ⟨_,_,_,_,_,f⟩ := a
  cases r : c.tape with
  | nil => exact False.elim (g r)
  | cons b w =>
    rw [r] at f
    obtain ⟨_,v,h,_⟩ := f.pop
    rw [event v f.clock]
    cases b
    · exact fun j => j.2 (zero f v)
    rw [f.clock] at v
    have k := (ForwardWitness.one v h).1
    omega

end Rule30.Rotor.Front.Pair.Compass.Duo

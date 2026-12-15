import Rule30.ForwardRhythmTrip

/-!
All decisions after the first return depend on the readback.
The next marker and its period are available before the second
return. The front resumes on the same ray and the same clock.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level scale)
open ForwardEdge (compare)
open ForwardLocal (now total rate inject within)

def Redirect (d : Nat) (z : Edge) (c : Bool) (b r : Nat) (y : Edge) :=
  ∃ s u, Signal d z (depart c) s ∧ b<s ∧ s<u ∧ Turn d z c u y ∧ now d y.port.pose<r

def Write (d : Nat) (z : Edge) (v : Bool) (x : Desk) (t : Nat) (y : Edge) :=
  let a := now d x
  let r := now d (coast d x t)
  ∃ b, Trip d z 0 2 (outbound v) a b ∧
    let c := compare d z.port a b
    Trip d z 9 4 (inbound c) b r ∧ Redirect d z c b r y

variable {p : Program} {O d n t u b r : Nat} {z y e : Edge} {w : Word}
  {x : Desk} {v : Bool} {i : Int}

theorem Write.unique (f : Write d z v x t y) (g : Write d z v x u e) : t=u ∧ y=e := by
  obtain ⟨_,a,l,_,_,_,_,_,k,_⟩ := f
  obtain ⟨_,a',l',_,_,_,_,_,k',_⟩ := g
  obtain rfl := a.unique a'
  have h := l.unique l'
  simp only [now,coast] at h
  exact ⟨inject d (by omega),(k.unique k').2⟩

theorem Write.forward (f : Write d z v x t y) : x.time<t := by
  obtain ⟨_,a,b,_⟩ := f
  have i := Nat.lt_trans a.forward b.forward
  by_cases l : t≤x.time
  · have := within d l
    simp only [now,coast] at i
    omega
  omega

theorem Track.redirect (h : Track p O n w z) (v : Bool)
    (a : 128*budget (data p).length (scale n w)<budget (data p).length O+t)
    (k : budget (data p).length O+t<132*budget (data p).length (scale n w))
    (l : b=t+gain v*budget (data p).length (scale n w))
    (m : r=b+rest v*budget (data p).length (scale n w)) :
    ∃ y, Redirect (data p).length z v b r y ∧ Track p O n (w++[v]) y ∧ y.mode=v := by
  obtain ⟨s,g,c⟩ := h.signal (depart v)
  obtain ⟨u,y,i,j,o⟩ := h.turn v
  have e : y.mode=v := by obtain ⟨_,_,_,_,_,_,_,e⟩ := i;exact e
  have q := j.early
  rw [ForwardBounce.scale_put,rate] at q o
  have f := total (data p).length y.port.pose O
  rw [j.placed.date,e,ForwardBounce.scale_put,rate,rate _ 8] at f
  refine ⟨y,⟨s,u,g,?_,?_,i,?_⟩,j,e⟩ <;>
    cases v <;> simp [factor,depart,gain,rest] at c f o l m <;> omega

theorem Track.write (h : Track p O n w z) (f : Active p O true n w x i) (v : Bool) :
    ∃ t y, Write (data p).length z v x t y ∧ Track p O n (w++[v]) y ∧
      y.mode=v ∧ Active p O true n (w++[v]) (coast (data p).length x t) i := by
  let d := (data p).length
  let m := x.time+gain v*scale n w
  let t := m+rest v*scale n w
  let b := now d (coast d x m)
  have k : b=now d x+gain v*budget d (scale n w) := by
    simp only [b,now,coast,m,ForwardDuet.times,rate d (gain v)];omega
  have l : now d (coast d x t)=b+rest v*budget d (scale n w) := by
    simp only [b,now,coast,t,ForwardDuet.times,rate d (rest v)];omega
  have e : O+t=point true n (w++[v]) := by
    have a := f.date
    rw [point,base,if_pos rfl] at a
    rw [point,base,if_pos rfl,ForwardBounce.scale_put,ForwardBounce.stage_put]
    unfold t m
    cases v <;> simp [gain,rest,ForwardBounce.Digit] <;> omega
  obtain ⟨u,j⟩ := f.between
  obtain ⟨q,o⟩ := h.trips v u j k l
  obtain ⟨y,s,a,c⟩ := h.redirect v u j k l
  have z' : compare d z.port (now d x) b=v := h.readback f v
  have r := point_level true n w
  have m' := point_level true n (w++[v])
  rw [←f.date] at r
  rw [←e] at m'
  have g := f.ready.move r (show x.time≤t by unfold t m;omega) m' (ForwardBounce.deeper ..)
  refine ⟨t,y,⟨b,q,?_⟩,a,c,g,e,f.clock⟩
  dsimp only
  rw [z']
  exact ⟨o,s⟩

end Rule30.ForwardRhythm

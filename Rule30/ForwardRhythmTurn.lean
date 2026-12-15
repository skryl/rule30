import Rule30.ForwardRhythmBell

/-!
A release follows one final accelerated handoff. The marker moves
left on 01, stopping with both rear walkers frozen. Its new clock
starts immediately at this contact.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (coast level scale AtLevel)
open ForwardLocal (now total rate)

def Turn (d : Nat) (z : Edge) (v : Bool) (r : Nat) (y : Edge) :=
  ∃ u a t, Bell d z.stored (rise z.mode+depart v) u a ∧
    Race d 64 512 a t y.stored ∧
    let b := coast d z.port.pose (z.port.pose.time+(u+t))
    now d b=r ∧ Seek b y.port ∧ y.mode=v

variable {p : Program} {O n d r s : Nat} {v : Bool} {z y e : Edge} {w : Word}

theorem Turn.unique (f : Turn d z v r y) (g : Turn d z v s e) : r=s ∧ y=e := by
  obtain ⟨_,_,_,i,j,rfl,k,l⟩ := f
  obtain ⟨_,_,_,i',j',rfl,k',l'⟩ := g
  obtain ⟨rfl,rfl⟩ := i.unique i'
  obtain ⟨rfl,u⟩ := j.unique j'
  have m := k.unique k'
  have t := l.trans l'.symm
  cases y
  cases e
  exact ⟨rfl,(Edge.mk.injEq ..).mpr ⟨m,t,u⟩⟩

theorem target (n : Nat) (w : Word) (v : Bool) :
    AtLevel (factor v*scale n (w++[v])) (level n w+5) := by
  refine ⟨if v then 11 else 10,?_⟩
  rw [ForwardBounce.scale_put,scale,Nat.pow_add 2 (level n w) 5,show 2^5=32 from rfl]
  cases v <;> simp [factor] <;> omega

theorem release (b v : Bool) (n : Nat) (w : Word) :
    factor b*scale n w+((4+8*(rise b+depart v))*scale n w+8*scale n w)=
      factor v*scale n (w++[v]) := by
  rw [←Nat.add_assoc,timing,ForwardBounce.scale_put]
  cases v <;> simp [factor,depart] <;> omega

theorem Track.turn (h : Track p O n w z) (v : Bool) :
    ∃ r y, Turn (data p).length z v r y ∧ Track p O n (w++[v]) y ∧
      budget (data p).length O+r=
        factor v*budget (data p).length (scale n (w++[v]))+z.port.pose.lag := by
  let d := (data p).length
  let q := scale n w
  let u := (4+8*(rise z.mode+depart v))*q
  let t := z.port.pose.time+(u+8*q)
  let a := coast d z.port.pose t
  have e : O+t=factor v*scale n (w++[v]) := by
    rw [show O+t=O+z.port.pose.time+(u+8*q) by unfold t;omega,h.placed.date]
    exact release z.mode v n w
  have i := h.placed.level
  rw [←h.placed.date] at i
  have k := target n w v
  have j := k
  rw [←e] at j
  have m := (ready h.placed).move i (show z.port.pose.time≤t from Nat.le_add_right ..) j (by omega)
  obtain ⟨b,l,o⟩ := m.seek e k
  refine ⟨now d a,⟨b,v,size d (8*q)⟩,⟨u,_,8*q,?_,amplify ..,rfl,l,rfl⟩,⟨?_,?_⟩,?_⟩
  · rw [h.clock]
    exact bell ..
  · rw [ForwardBounce.level_put];exact o
  · rw [ForwardBounce.scale_put]
  rw [total]
  change budget d (O+t)+z.port.pose.lag=_
  rw [e,rate]

end Rule30.ForwardRhythm

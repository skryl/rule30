import Rule30.CompassSirenRepeatGuard

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

/-- A double reading needs no test for a nonterminal event, even at
the final visit. Both readings can be taken on the same desired phase. -/
def Mark (p : Target) (w : Word) (L r floor skip : Nat) :=
  ∃ m≥floor, ∃ s≥m, At p w m s ∧ m%4=0 ∧
    ∃ e d, Guard (board p) (3*m) e ∧ Ready (board p) (3*m) d ∧
    ∃ i<L, ∃ j<L,
      let t := date p s (3*m) e (skip+i+1)
      let u := date p s (3*m) d (skip+L+1+j)
      t%L=r%L ∧ u%L=r%L ∧ Low p w m t ∧ Low p w m u

variable {p : Target} {w : Word}

theorem exact (p : Target) (w : Word) {L : Nat} (odd : L%2=1)
    (r floor skip : Nat) :
    Halts next p.marked (initial p.prog w) ↔ Mark p w L r floor skip := by
  constructor
  · intro h
    obtain ⟨m,y,s,b,_,v,g,_,_⟩ := supply h floor 0
    obtain ⟨e,a⟩ := protect (board p) (3*m)
    obtain ⟨d,z⟩ := tune (board p) (3*m)
    obtain ⟨i,f,c⟩ := synchronized odd p s (3*m) e (skip+1) r
    obtain ⟨j,l,u⟩ := synchronized odd p s (3*m) d (skip+L+1) r
    rw [show skip+1+i=skip+i+1 by omega] at c
    exact ⟨m,y,s,b,v.1,v.2.1,e,d,a,z,i,f,j,l,c,u,(confirm v.1 v.2.1 a z _ _).mpr g⟩
  rintro ⟨m,_,s,_,v,f,e,d,a,z,_,_,_,_,_,_,b,c⟩
  obtain ⟨i,_,u⟩ := authentic (present v f a b) z c
  exact ⟨i,u⟩

/-- Once a full repeat interval has elapsed, the physical site is east
of the numerical launch date, measured from the origin. -/
theorem east (p : Target) (m s d k : Nat) :
    (s : Int)<ray p m+↑(date p s (3*m) d (k+1)) := by
  let q := board p
  let j := 3*m
  have a := (q.e.bounds (q.i+(j+4))).2
  have f : 2*q.e.spacing (q.i+(j+4))=scale p*(2^j*32) := by
    change 2*(q.e.period*2^(q.i+(j+4)))=(q.e.period*2^q.i)*(2^j*32)
    rw [Nat.pow_add,Nat.pow_add 2 j 4,show 2^4=16 from rfl,Nat.mul_comm 2]
    simp only [Nat.mul_assoc]
  rw [f] at a
  have b : 32≤d+32*(k+1) := by omega
  have u := Nat.mul_le_mul_left (scale p) (Nat.mul_le_mul_left (2^j) b)
  change (s : Int)<0-↑(q.e.distance (q.i+(j+4)))+↑(s+scale p*(2^j*(d+32*(k+1))))
  omega

/-- Geometry only. The earliest light-cone contact of a cell at
(x,t) with a stationary detector at y≤x is at t+x−y. This says
nothing about the cell value at that later spacetime point. -/
def Phase (p : Target) (m t y : Nat) :=
  (y:Int)≤ray p m+↑t ∧ ∃ i:Nat, 2≤i ∧
    2*(t:Int)+ray p m-y=11*(i:Int)+9

theorem portPhase (p : Target) (s m y d b : Nat) (l : y+31≤s) :
    ∃ i<11, Phase p m (date p s (3*m) d (b+i+1)) y := by
  let r := ((6*(9+(y:Int)-ray p m))%11).toNat
  obtain ⟨i,v,h⟩ := synchronized (L:=11) (by decide) p s (3*m) d (b+1) r
  rw [show b+1+i=b+i+1 by omega] at h
  have a := east p m s d (b+i)
  have c := later p s (3*m) d (b+i+1)
  let t := date p s (3*m) d (b+i+1)
  change t%11=r%11 at h
  change (s:Int)<ray p m+↑t at a
  change s+_≤t at c
  refine ⟨i,v,by omega,((2*(t:Int)+ray p m-y)/11).toNat,?_,?_⟩
  · omega
  change 2*(t:Int)+ray p m-y=_
  dsimp only [r] at h
  omega

/-- Both readings with the right phase for the same downstream station
are available before the following packet. The missing step is a wire. -/
theorem twoPoints (h : Halts next p.marked (initial p.prog w)) (y skip : Nat) :
    ∃ m s t, At p w m s ∧ m%4=0 ∧ At p w (m+4) t ∧
      ∃ e d, Guard (board p) (3*m) e ∧ Ready (board p) (3*m) d ∧
      ∃ i<11, ∃ j<11,
        let u := date p s (3*m) e (skip+i+1)
        let v := date p s (3*m) d (skip+11+j+1)
        u<v ∧ v<t ∧ Low p w m u ∧ Low p w m v ∧ Phase p m u y ∧ Phase p m v y := by
  obtain ⟨m,a,s,l,t,q,f,g,x⟩ := supply h (y+31) (skip+23)
  obtain ⟨e,c⟩ := protect (board p) (3*m)
  obtain ⟨d,b⟩ := tune (board p) (3*m)
  obtain ⟨i,z,w₁⟩ := portPhase p s m y e skip (by omega)
  obtain ⟨j,o,w₂⟩ := portPhase p s m y d (skip+11) (by omega)
  have r := (confirm q.1 q.2.1 c b (skip+i) (skip+11+j+1)).mpr f
  refine ⟨m,s,t,q.1,q.2.1,g,e,d,c,b,i,z,j,o,?_,x d b.1 _ (by omega),r.1,r.2,w₁,w₂⟩
  have := c.1
  have : e+32*(skip+i+1)<d+32*(skip+11+j+1) := by omega
  unfold date delay
  obtain ⟨v,k⟩ := Retry.dyadic p
  rw [k]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) _

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

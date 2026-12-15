import Rule30.ForwardLocalRing

/-!
For each bit the walker runs at +16 until a rise. It continues
at +16 on left moves of the rear pair and slows by 58 or 59
units on right moves. At the fall it returns to the origin at
+16. This cancels both contact delays without measuring either.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget launch)
open Pulse (Word)
open ForwardBounce (Desk coast level scale date point stage depth)

def penalty (v : Bool) := if v then 59 else 58

def Write (d : Nat) (a : Desk) (v : Bool) (x : Desk) (t : Nat) :=
  ∃ b c k y z, First d a x b ∧ Steps 16 0 (now d b-now d x) y ∧
    probe d b c k ∧ ride d 16 (penalty v) b c y z ∧
    Home 16 (now d c) z (now d (coast d x t))

inductive Emit (d : Nat) (a : Desk) : Word → Desk → Desk → Prop
  | done {x} : Emit d a [] x x
  | put {h w x t y} : Write d a h x t →
      Emit d a w (coast d x t) y → Emit d a (h::w) x y

variable {d O t u n : Nat} {a b x y : Desk} {v : Bool} {w r z : Word}
  {Ready : Desk → Prop}

theorem Write.unique (h : Fast O d Ready) (f : Write d a v x t) (g : Write d a v x u) :
    t=u := by
  obtain ⟨_,_,_,_,_,b,i,j,k,l⟩ := f
  obtain ⟨_,_,_,_,_,b',i',j',k',l'⟩ := g
  obtain rfl := b.unique h b'
  obtain ⟨rfl,rfl⟩ := probe_unique j j'
  obtain rfl := i.exact.trans i'.exact.symm
  obtain rfl := ((fare j ..).mp k).trans ((fare j ..).mp k').symm
  have z := l.unique l'
  simp only [now,coast] at z
  exact inject d (by omega)

theorem Write.forward (f : Write d a v x t) : x.time<t := by
  obtain ⟨_,_,_,_,_,b,_,j,_,l⟩ := f
  have e := Nat.lt_trans b.2.1 (ahead j)
  have m {z : Int} {r s} (g : Home 16 r z s) : r≤s := by
    induction g with
    | stop => exact Nat.le_refl _
    | tick _ _ ih => omega
  have k := Nat.lt_of_lt_of_le e (m l)
  by_cases p : t≤x.time
  · have := within d p
    simp only [now,coast] at k
    omega
  omega

theorem Emit.unique (h : Fast O d Ready) (f : Emit d a z x b) (g : Emit d a z x y) :
    b=y := by
  induction f generalizing y with
  | done => cases g;rfl
  | put f _ ih =>
    cases g with
    | put g k =>
      obtain rfl := f.unique h g
      exact ih k

theorem front_bound (n : Nat) (r : Word) : 2^(depth n r)≤2*scale n r := by
  rw [scale,Nat.mul_comm,←Nat.pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  cases r with
  | nil => change 3*n+1≤_;simp [level,Queue.limit]
  | cons b r => unfold depth level Queue.limit;rw [List.length_cons];split <;> omega

theorem at_size (g : level 0 w≤level n r) : ∃ k, scale n r=size w k := by
  let k := n+r.length-w.length
  refine ⟨k,?_⟩
  have e : level n r=level 0 w+3*k := by
    unfold level Queue.limit at *
    unfold k
    omega
  rw [scale,e,Nat.pow_add,Nat.pow_mul,size,scale]

theorem System.approach (s : System d w a Ready) (g : level 0 w≤level n r)
    (f : Ready x) (h : launch 0 w+x.time=date n r) :
    ∃ b c j, First d a x b ∧ probe d b c j ∧ c.time-b.time=32*scale n r ∧
      budget d (launch 0 w)+now d c<96*budget d (scale n r) := by
  obtain ⟨k,m⟩ := at_size g
  have e := ForwardBounce.point_depth true n r
  change launch 0 w+x.time=point true n r at h
  rw [←h] at e
  have l := Nat.lt_of_lt_of_le (s.fast.prompt f e) (within d (front_bound n r))
  rw [rate,m] at l
  change launch 0 w+x.time=date n r at h
  have u := total d x (launch 0 w)
  rw [h,ForwardBounce.date_stage,ForwardDuet.times,rate,m] at u
  have i := within d (ForwardBounce.stage_range n r).2
  rw [rate,m] at i
  obtain ⟨b,v,p,q⟩ := s.wait (x:=x) k (by omega) (by omega)
  have j := size_factor w k 5
  rw [show 2^5=32 from rfl] at j
  have z : ForwardBounce.AtLevel (launch 0 w+b.time) (level 0 w+3*k+5) := ⟨0,by rw [q,j];simp⟩
  obtain ⟨c,t,_,y⟩ := s.fast.obtainNext p z
  have o := s.fast.early p z t
  rw [j,rate] at o
  rw [q,j] at y
  have b' := total d c (launch 0 w)
  rw [y,ForwardDuet.times,rate] at b'
  rw [m]
  exact ⟨_,_,_,v,t,by omega,by omega⟩

theorem System.write (s : System d w a Ready) (g : level 0 w≤level n r)
    (f : Ready x) (h : launch 0 w+x.time=date n r) (v : Bool) :
    ∃ t, Write d a v x t ∧ launch 0 w+t=date n (r++[v]) := by
  obtain ⟨b,c,j,l,p,q,u⟩ := s.approach g f h
  let t := x.time+2*penalty v*scale n r
  have e : launch 0 w+t=date n (r++[v]) := by
    rw [show launch 0 w+t=(launch 0 w+x.time)+2*penalty v*scale n r by unfold t;omega,
      h,ForwardBounce.date_stage,ForwardBounce.date_stage,
      ForwardBounce.scale_put,ForwardBounce.stage_put]
    cases v <;> simp [penalty,ForwardBounce.Digit] <;> omega
  have z := total d (coast d x t) (launch 0 w)
  simp only [coast] at z
  rw [e,ForwardBounce.date_stage,ForwardBounce.scale_put,ForwardDuet.times,
    rate d 16,rate d 8] at z
  have i : now d c≤now d (coast d x t) := by
    simp only [coast]
    omega
  refine ⟨t,⟨b,c,j,_,_,l,steps _ _ _,p,(fare p 16 _ _ (penalty v)).mpr rfl,
    returnTo (.inl rfl) i ?_⟩,e⟩
  have m : now d (coast d x t)=now d x+2*penalty v*budget d (scale n r) := by
    simp only [now,coast,t,ForwardDuet.times,rate d (2*penalty v)]
    omega
  have y := l.2.1
  rw [charge,q,rate d 32,m]
  cases v <;> simp [penalty] <;> omega

end Rule30.ForwardLocal

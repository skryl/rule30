import Rule30.CompassWinchMultiply

/-!
The pair follows its two rays throughout a return. The end of the
countdown selects an ordinary tick. No division of an observed position
or time is needed in order to restart on that tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk AtLevel level stage scale depth point)
open Trident (Bank)
open Trestle (period)

def Pause (d : Nat) (a : Desk) (t : Nat) (b : Desk) :=
  budget d a.time+t=budget d b.time ∧ b.lag=a.lag ∧ b.scene=Ruler.frame a.scene t

def Return (d j : Nat) (a : Desk) (v : Bank) (s : Int) (b : Desk) (z : Bank) :=
  ∃ i E h t, Capture v s i E h ∧ Expand d j E h t z ∧ Pause d a (i+t) b

variable {a b c : Desk} {v z z' : Bank} {s : Int} {d t i j n m : Nat} {p : Program}
  {w l r : Word}

theorem Pause.unique (f : Pause d a t b) (g : Pause d a t c) : b=c := by
  obtain ⟨h,u,q⟩ := f
  obtain ⟨h',u',q'⟩ := g
  have e := ForwardLocal.inject d (h.symm.trans h')
  cases b
  cases c
  exact (Desk.mk.injEq ..).mpr ⟨e,q.trans q'.symm,u.trans u'.symm⟩

theorem Return.unique (f : Return d i a v s b z) (g : Return d i a v s c z') :
    b=c ∧ z=z' := by
  obtain ⟨_,_,_,_,x,y,k⟩ := f
  obtain ⟨_,_,_,_,x',y',k'⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := x.unique x'
  obtain ⟨rfl,rfl⟩ := y.unique y'
  exact ⟨k.unique k',rfl⟩

theorem shifted (n m : Nat) (l : Word) :
    stage (n+(m+1)) l=8^m*(8*stage n l) := by
  have z : 2^(3*(n+(m+1)))=8^m*(8*2^(3*n)) := by
    rw [Nat.mul_add,Nat.pow_add,Nat.pow_mul 2 3 (m+1),show 2^3=8 from rfl,Nat.pow_succ]
    ac_rfl
  unfold stage
  rw [Queue.formula,Queue.formula,z,Nat.mul_add 8,Nat.mul_add (8^m)]
  rw [Nat.mul_assoc,Nat.mul_assoc]

theorem depth_shift (n m : Nat) (r l : Word) (q : r.length≤m) :
    rank n r+1≤ForwardBounce.depth (n+(m+1)) l := by
  unfold rank level Queue.limit ForwardBounce.depth
  split <;> omega

theorem end_level (n : Nat) (r : Word) :
    AtLevel (16*scale n r) (rank n r+1) := by
  refine ⟨0,?_⟩
  rw [Nat.pow_succ,duration]
  omega


theorem rejoin (g : Ready p w a)
    (h : launch 0 w+a.time=16*scale n r)
    (f : budget (width p) (16*scale n r)+t=age (width p) (n+(m+1)) l)
    (e : r.length≤m) (k : j≤rank n r) (q : a.lag<period (width p) j) :
    ∃ b, Pause (width p) a t b ∧ Good p w b (settled (width p) j a.lag) ∧
      launch 0 w+b.time=stage (n+(m+1)) l := by
  let N := n+(m+1)
  let T := stage N l
  let O := launch 0 w
  let d := width p
  have u : O+a.time≤T := by
    rw [←h] at f
    by_cases z : T<O+a.time
    · have p' := ForwardLocal.less d z
      change budget d (O+a.time)+t=budget d T at f
      omega
    omega
  let y := T-O
  have y' : O+y=T := by unfold y;omega
  have i : a.time≤y := by omega
  have z : budget d (y-a.time)=t := by
    rw [←h] at f
    change budget d (O+a.time)+t=budget d T at f
    have e' : T=O+a.time+(y-a.time) := by omega
    rw [e',ForwardDuet.times d (O+a.time) (y-a.time)] at f
    omega
  have x := end_level n r
  rw [←h] at x
  have a' := ForwardBounce.point_depth false N l
  change AtLevel T _ at a'
  rw [←y'] at a'
  have b' := depth_shift n m r l e
  have k' := (fast p w).move g x i a' b'
  refine ⟨ForwardBounce.coast d a y,⟨?_,rfl,?_⟩,⟨Trestle.home d j a.lag,
    ⟨k',?_,j,q,?_,rfl⟩,?_,rfl⟩,y'⟩
  · rw [←z,←ForwardDuet.times,Nat.add_sub_of_le i]
    rfl
  · simp only [ForwardBounce.coast,z]
  · change 0<O+y
    rw [y']
    exact (ForwardBounce.stage_range ..).1
  · obtain ⟨s,v⟩ := a'
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_trans (show j≤rank n r+1 by omega) b')) ⟨_,v⟩
  simp [Trident.Fresh,Trestle.home,d,q]

end Rule30.Rotor.Front.Pair.Compass.Winch

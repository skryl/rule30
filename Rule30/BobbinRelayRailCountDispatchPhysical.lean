import Rule30.BobbinRelayRailCountBranch

/-!
Physical positions of the zero dispatcher and every following S5
register. The sole diagnostic intervention tests the first register from the generated
positivity contact. The readout uses predetermined moving samples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
open RingScan Shadow.Control
set_option Elab.async false

def span (n d j : Nat) := n+d+52+36*j
def launch (n d : Nat) := date (span n d 0) (d+8)
def time (n d j : Nat) := date (span n d (j+1)) (d+8+3*(j+1))
def site (n d : Nat) : Int := ↑(launch n d)-↑(n+4 : Nat)
def ray (n j i : Nat) := n+15+36*j+i
def place (n d j i : Nat) : Int := ↑(time n d j)-↑(ray n j i)
def trial (x : Tape) (n d : Nat) (v : Bool) := Rec.trial (row x) (launch n d) (site n d) v

variable {x : Tape} {n k d : Nat} {f : Program}

theorem before (n d j : Nat) : launch n d<time n d j := by
  have a := Nat.lt_two_pow_self (n:=span n d (j+1))
  have b : 2^(span n d 0)*2≤2^(span n d (j+1)) := by
    rw [←Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) (by unfold span;omega)
  unfold launch time date
  unfold span at *
  omega

theorem contactAt (h : Ready (passes x d) n k (input (Rail.stock f 0))) :
    run (row x) (launch n d) (site n d)=positive k := by
  have e := observe x (span n d 0) (d+8) (n+4) (by unfold span;omega) (by unfold span;omega)
  rw [passes_add] at e
  simpa only [launch,site,atTime,Cascade.frame,Int.zero_add] using e.trans (contact h)

theorem ordinaryAt (h : Ready (passes x d) n k (input (Rail.stock f 0)))
    (j i : Nat) (hi : i<36) :
    run (row x) (time n d j) (place n d j i)=result f (positive k) j i := by
  have e := observe x (span n d (j+1)) (d+8+3*(j+1)) (ray n j i)
    (by unfold span;omega) (by unfold span ray;omega)
  rw [passes_add,passes_add] at e
  simpa only [time,place,atTime,Cascade.frame,Int.zero_add] using e.trans (read h j i hi)

theorem only (h : Ready (passes x d) n k (input (Rail.stock f 0)))
    (v : Bool) (i : Int) :
    trial x n d v i≠run (row x) (launch n d) i ↔ i=site n d ∧ v≠positive k := by
  by_cases e : i=site n d
  · subst i;simp [trial,Rec.trial,contactAt h]
  simp [trial,Rec.trial,e]

theorem forcedAt (h : Ready (passes x d) n k (input (Rail.stock f 0)))
    (v : Bool) (i : Nat) (hi : i<36) :
    run (trial x n d v) (time n d 0-launch n d) (place n d 0 i)=result f v 0 i := by
  let m := span n d 0
  have a (r : Nat) (hr : r<m) :
      Rec.edited x (n+4) (launch n d) v r=replace (passes (passes x d) 8) (n+4) v r := by
    rw [Rec.edited,launch,replace,replace]
    rw [observe _ _ _ _ (by unfold m span;omega) hr,passes_add]
  have l : ray n 0 i<m := by unfold m ray span;omega
  have e := Rec.elapsed (Rec.edited x (n+4) (launch n d) v)
    m (span n d (0+1)) (d+8) (3*(0+1)) (ray n 0 i)
    (by unfold m span;omega) (by unfold m span;omega) l
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt e.1)).symm.trans
    (e.2.trans ((Rec.equalPasses a _ _ l).trans (edited h v 0 i hi)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch

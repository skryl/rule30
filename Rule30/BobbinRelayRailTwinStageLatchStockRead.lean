import Rule30.BobbinRelayRailTwinStageLatchStockBoot

/-!
Two observations of one ordinary orbit. The trigger itself is a
scheduled inverse-prefix sample. A later copy of the reset count has
a linear-time front. For any public bound N, sample q=N,N−1,… until
the first low. It occurs at q=j and is followed by the dormant marker.
Values after the marker are unrestricted. Both probes move.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def board (k j : Nat) := RingScan.row (initial k j)
def tap (k r : Nat) := cut (base k) r+1
def clock (k r : Nat) := 26+date (tap k r+1) (345*r)
def farRay (k N : Nat) := cut (base k) (2*N+1)-1
def when (N q : Nat) := 26+(1980*(2*N+1)-2325*q)

variable {k j r N q : Nat}

theorem cell (hk : 0<k) (l : j≤22*k) (r : Nat) :
    Rule30.run (board k j) (clock k r) (↑(clock k r)-↑(tap k r))=(r != j) := by
  have s := (boot hk l).schedule r r (Nat.le_refl _)
  have v : visit (steps (initial k j) 26) r (tap k r)=(r != j) := by
    apply (s.shape 1 (by decide)).trans
    change plate (r==j) 1=(!(r==j))
    cases (r==j) <;> decide +kernel
  have e := observe (steps (initial k j) 26) (tap k r+1) (345*r) (tap k r)
    (by unfold tap cut;omega) (by omega)
  rw [run_eq,←steps_add,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,board,clock] using
    (e.trans v)

theorem front (hk : 0<k) (l : j≤22*k) (a : j≤q) (b : q≤N) :
    Rule30.run (board k j) (when N q) (↑(when N q)-↑(farRay k N))=(q != j) := by
  have u := ((boot hk l).after (2*N+1) (by omega)).state.front
  rw [show cut (base k) (2*N+1)=farRay k N+1 by unfold farRay cut;omega] at u
  have v := forward_sample (r:=155*(2*N+1-q)) (front_count u) (by omega)
  rw [visit,run_eq,Repeat.cancelLate _ (by omega),←steps_add,←run_eq,
    show 26+(15*(155*(2*N+1-q))-345*(2*N+1))=when N q by unfold when;omega] at v
  have e : (155*(2*N+1-q) != 155*(2*N+1-j))=(q != j) := by
    by_cases h : q=j
    · subst q; simp
    · rw [bne_iff_ne.mpr (by omega : 155*(2*N+1-q)≠155*(2*N+1-j)),bne_iff_ne.mpr h]
  rw [e] at v
  simpa only [atTime,Cascade.frame,Int.zero_add,board] using v

theorem flag (hk : 0<k) (l : j≤22*k) (b : j≤N) :
    Rule30.run (board k j) (when N j+1) (↑(when N j+1)-↑(farRay k N))=true := by
  have u := ((boot hk l).after (2*N+1) (by omega)).state.front
  rw [show cut (base k) (2*N+1)=farRay k N+1 by unfold farRay cut;omega] at u
  have v := front_bit u
  rw [visit,run_eq,Repeat.cancelLate _ (by omega),←steps_add,←run_eq,
    show 26+(15*(155*(2*N+1-j))+1-345*(2*N+1))=when N j+1 by unfold when;omega] at v
  simpa only [atTime,Cascade.frame,Int.zero_add,board] using v

theorem exteriorEast (k j : Nat) (p : Int) (h : 0<p) : board k j p=false := blank _ _ h

theorem exteriorWest (k j i : Nat) (h : base k+3622*j+31≤i) (l : base k+3570≤i) :
    board k j (-↑i)=supply 0 true (i-44) := by
  rw [board,RingScan.row,if_neg (by omega),show (-(-↑i:Int)).toNat=i by omega,
    initial,Rec.concat,if_neg (by omega),finite _ _ _ (by omega)]
  have e (t a : Nat) (la : 3570≤a) :
      supply 0 true (a+2932*t)=supply 0 true a := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic _ (by omega),ih]
  have z := e k (i-base k) (by unfold base at *; omega)
  rw [show i-base k+2932*k=i-44 by unfold base at *;omega] at z
  exact z.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock

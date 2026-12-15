import Rule30.DoubleRelayOrbitContact

/-!
The emitted pulse also supplies an odometer. The initial X bank and
the returned zero bit recur at every launch. Only the finite launch
prefix must return. Nothing is assumed about the fresh lower storage.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Ruler Arithmetic

def cadence (k : Nat) := 2^(12+10*k)

private theorem small (k : Nat) : 9*k+8<2^(4+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.pow_succ]
    have m : 16≤2^(4+k) := by
      rw [Nat.pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    omega

theorem returns (x : Row) (b : Int) (k : Nat)
    (east : ∀ j≥b+length k, x j=false) (t : Nat) (j : Int) (hj : b≤j) :
    frame x (t+cadence k) j=frame x t j := by
  rw [cadence,show 12+10*k=4+k+(9*k+8) by omega]
  exact RayPeriod.blank east _ _ (small k) t j (by unfold length;omega)

theorem loadedAgain (a k m t : Nat) (j : Int) (hj : -base k≤j) :
    frame (seed a k) (cadence k*m+t) j=frame (seed a k) t j := by
  have f : ∀ j≥ -base k+length k, seed a k j=false := by
    intro i hi
    unfold base length at hi
    rw [seed,if_neg (by omega),if_neg (by omega)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show cadence k*m+cadence k+t=cadence k*m+t+cadence k by omega,
      returns _ _ k f _ _ hj,ih]

structure Rig where
  x : Row
  q : Bool
  p : Nat
  pos : 0<p
  active : Lead x q
  fixed : ∀ j≥0, frame x p j=x j

def install {a k : Nat} (fa : a<2^k) : Rig where
  x := launch a k
  q := decide (a=0)
  p := cadence k
  pos := Nat.two_pow_pos _
  active := leading fa
  fixed := by
    intro j hj
    have b : ∀ i≥(0:Int)+length k, launch a k i=false := by simpa using bounded a k
    simpa [Ruler.origin] using returns _ _ k b 0 j hj

def loc (i : Nat) : Int := -1-i
def read (y : Row) : Tape := fun i => y (loc i)

namespace Rig
variable (c : Rig)

def mount (v : Tape) : Row := fun j => if j<0 then v (-1-j).toNat else c.x j
def shift (t : Nat) : Transform := fun v => read (frame (c.mount v) t)
def phase (n : Nat) := frame c.x (c.p*n)

theorem west (v : Tape) (i : Nat) : c.mount v (loc i)=v i := by
  rw [mount,if_pos (by unfold loc;omega),show (-1-loc i).toNat=i by unfold loc;omega]

theorem lawful (t : Nat) : Unitriangular (c.shift t) := by
  intro u v i a
  rw [←c.west u i,←c.west v i]
  have s : ∀ j, loc i+↑t-↑t<j → c.mount u j=c.mount v j := by
    intro j hj
    unfold mount
    split
    · exact a _ (by unfold loc at hj;omega)
    · rfl
  have g := Routing.Op.edge (c.mount u) (c.mount v) t (loc i+↑t) s
  rw [Int.add_sub_cancel] at g
  exact g

theorem east (n : Nat) : ∀ j≥0, c.phase n j=c.x j := by
  induction n with
  | zero => simp [phase,Ruler.origin]
  | succ n ih =>
    rw [phase,Nat.mul_succ,Ruler.add]
    intro j hj
    exact (Ruler.same ih c.p j hj).trans (c.fixed j hj)

theorem full (n : Nat) : c.mount (read (c.phase n))=c.phase n := by
  funext j
  rw [mount]
  split
  · rw [read,show loc (-1-j).toNat=j by unfold loc;omega]
  exact (c.east _ _ (by omega)).symm

theorem runPhase (n : Nat) :
    iterate (c.shift c.p) n Odometer.blank=read (c.phase n) := by
  induction n with
  | zero =>
    funext i
    rw [phase,Nat.mul_zero,Ruler.origin,read,c.active.west _ (by unfold loc;omega)]
    rfl
  | succ n ih =>
    change c.shift c.p (iterate (c.shift c.p) n Odometer.blank)=_
    rw [ih,shift,full,phase,phase,Nat.mul_succ,Ruler.add]

def bound (i : Nat) := 2*(c.p*2^i)-1

theorem edge (n : Nat) : c.phase n (-2*↑(c.p*n:Nat))=true := by
  have v := ((c.active.many (c.p*n)).packet 0 (by decide)).symm
  have h : (packLead (alt c.q (c.p*n))).testBit 0=true := by cases alt c.q (c.p*n) <;> rfl
  rw [phase,frame,show -2*↑(c.p*n:Nat)+↑(c.p*n:Nat)=0+↑(0:Nat)-↑(c.p*n:Nat) by omega]
  exact v.trans h

def clock : Odometer.Clock where
  step := c.shift c.p
  lawful := c.lawful _
  bound := c.bound
  live := by
    intro i
    have z := Nat.mul_pos c.pos (Nat.two_pow_pos i)
    rw [c.runPhase,read,show loc (c.bound i)= -2*↑(c.p*2^i:Nat) by unfold bound loc;omega]
    exact c.edge _

theorem state (n : Nat) : c.clock.state n=read (c.phase n) := c.runPhase n

theorem decode (n w : Nat) :
    c.clock.decode id (read (c.phase n)) w=n%2^w := by
  rw [←c.state]
  exact c.clock.read (delay:=id) (fun _ _ _ _ => rfl) _ _ _ (fun _ _ => rfl)

def distance (i : Nat) := c.clock.tap i+1
def tap (i : Nat) := loc (c.clock.tap i)

theorem range (i : Nat) :
    i<c.distance i ∧ c.distance i≤2*(c.p*2^i) ∧ c.tap (i+1)<c.tap i := by
  have g : i≤c.clock.tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := c.clock.grows i;omega
  have b : c.clock.tap i≤c.bound i := c.clock.bounded i
  have z := Nat.mul_pos c.pos (Nat.two_pow_pos i)
  have t := c.clock.grows i
  unfold distance bound tap loc at *
  omega

end Rig
end Rule30.Two.SignedRelay.Restore.Orbit

import Rule30.DoubleRelayOrbitClock

/-!
Each digit i is visited at every multiple of 2^i launches. The raw
value at this visit is a binary digit of the phase. After the local
operation the only bias other than the received signal depends on the
geometry of the tap. All visits use one uninterrupted orbit.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Rig
open Ruler Arithmetic

variable (c : Rig)

def arrival (i : Nat) := c.distance i/2
def side (i : Nat) := decide (c.distance i%2=1)
def sense (i : Nat) := alt c.q (c.arrival i)
def bias (i : Nat) := (!c.side i) ^^ decide (c.arrival i%2=1)
def view (n i : Nat) : Row := fun j => frame (c.phase n) (c.arrival i) (j+c.tap i)
def written (n i : Nat) := output (c.view n i) (c.side i)
def out (n i : Nat) := A (c.written n i) ^^ c.bias i

private theorem unit : Unitriangular id := fun _ _ _ _ => rfl

theorem high (i m : Nat) :
    Agree (c.clock.tap i) (c.clock.state (2^i*m)) Odometer.blank := by
  induction m with
  | zero => rw [Nat.mul_zero];exact fun _ _ => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    intro j hj
    exact (c.clock.same unit (2^i*m) i j hj).trans (ih j hj)

theorem intact (i m : Nat) (j : Int) (hj : j>c.tap i) : c.phase (2^i*m) j=c.x j := by
  by_cases h : j<0
  · have v := c.high i m (-1-j).toNat (by unfold tap loc at hj;omega)
    rw [state,read,show loc (-1-j).toNat=j by unfold loc;omega] at v
    rw [c.active.west j h]
    exact v
  exact c.east _ _ (by omega)

theorem atTap (i m : Nat) : c.phase (2^i*m) (c.tap i)=decide (m%2=1) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,phase,Nat.mul_zero,Ruler.origin,c.active.west _ (by unfold tap loc;omega)]
    rfl
  | succ m ih =>
    have v := c.clock.flip unit (2^i*m) i
    simp only [Odometer.Clock.sample,id,state,read,←Nat.mul_succ] at v
    rw [Nat.mul_succ] at *
    change c.phase (2^i*m+2^i) (c.tap i)=(!c.phase (2^i*m) (c.tap i)) at v
    rw [v,ih]
    by_cases f : m%2=1
    · simp [f,show ¬(m+1)%2=1 by omega]
    simp [f,show (m+1)%2=1 by omega]

theorem position (i : Nat) :
    c.tap i= -2*↑(c.arrival i)-↑(c.side i).toNat := by
  have f : c.tap i= -(↑(c.distance i):Int) := by unfold distance tap loc;omega
  rw [f,arrival,side]
  by_cases h : c.distance i%2=1 <;> simp [h] <;> omega

private theorem matched (i m : Nat) (j : Int) (hj : 0<j) :
    c.view (2^i*m) i j=shifted c.x (c.arrival i) (j-(c.side i).toNat) := by
  have e := Ruler.same (a:=c.tap i+1)
    (fun s hs => c.intact i m s (by omega)) (c.arrival i) (j+c.tap i) (by omega)
  rw [view,e,frame,shifted,c.position]
  congr 1;omega

theorem gate (i m : Nat) : Gate (c.view (2^i*m) i) (c.side i) (c.sense i) := by
  have p := (c.active.many (c.arrival i)).packet
  intro j hj
  rw [c.matched i m _ (by omega)]
  by_cases f : c.side i=true
  · rw [f,label,if_pos rfl,show (1:Int)+j-↑true.toNat=0+j by simp;omega]
    rw [f] at hj
    exact p _ hj
  have g : c.side i=false := Bool.eq_false_iff.mpr f
  rw [g,label,if_neg (by decide),show (1:Int)+j-↑false.toNat=0+↑(j+1:Nat) by simp;omega]
  rw [g] at hj
  have l : j<4 := hj
  rw [←p (j+1) (by omega),sense]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl <;>
    cases alt c.q (c.arrival i) <;> rfl

theorem input (i m : Nat) :
    A (c.view (2^i*m) i)=(decide (m%2=1) ^^ !c.side i) := by
  have v := Routing.Op.edge (c.phase (2^i*m)) c.x (c.arrival i)
    (c.tap i+↑(c.arrival i)) (fun j hj => c.intact i m j (by omega))
  have lo : c.x (c.tap i)=false := c.active.west _ (by unfold tap loc;omega)
  rw [Int.add_sub_cancel,lo,atTap,Bool.xor_false] at v
  have b : run c.x (c.arrival i) (c.tap i+↑(c.arrival i))=(!c.side i) := by
    rw [c.position,show -2*↑(c.arrival i)-↑(c.side i).toNat+↑(c.arrival i)=
      -(↑(c.side i).toNat:Int)-↑(c.arrival i) by omega]
    have p := c.active.many (c.arrival i)
    cases c.side i
    · exact (p.packet 0 (by decide)).symm.trans (by cases alt c.q (c.arrival i) <;> rfl)
    · exact p.west (-1) (by decide)
  rw [b] at v
  rw [A,view,frame,Int.zero_add]
  exact (show ∀ x y z : Bool, (x ^^ y)=z → x=(z ^^ y) by decide) _ _ _ v

theorem update (i m : Nat) :
    c.out (2^i*m) i=(decide (m%2=1) ^^ c.q) := by
  rw [out,written,(c.gate i m).act.1,c.input,sense,alt,bias]
  exact (show ∀ b d q r : Bool,
    (((b ^^ !d) ^^ (q ^^ r)) ^^ (!d ^^ r))=(b ^^ q) by decide) _ _ _ _

theorem physical (n i : Nat) (j : Int) :
    c.written n i j=frame c.x (c.p*n+c.arrival i+delay (c.side i)) (j+c.tap i) := by
  have g : c.view n i=fun s => frame c.x (c.p*n+c.arrival i) (s-(-c.tap i)) := by
    funext s
    rw [view,phase,Ruler.add,show s-(-c.tap i)=s+c.tap i by omega]
  rw [written,output,g,Ruler.add c.x (c.p*n+c.arrival i)]
  rw [frame,Recurrent.translate,frame]
  congr 1;omega

end Rule30.Two.SignedRelay.Restore.Orbit.Rig

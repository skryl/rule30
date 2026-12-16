import Rule30.DoubleRelayBobbinTrackSwitchbackForkActive
import Rule30.QuickLibrarySteerBack

/-! Mount the first question directly on a selected existing ray.
Every sample on and east of that ray is retained. Future moving
clock witnesses follow from the longer and longer silent stretches. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track.Post.Resume (skew)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def target (x : Row) (T : Nat) (r : Int) : Row := fun j=>
  if j<r+↑T then contact true (wire id 0) (j-(r+↑T)) else run x T j

def mount (x : Row) (T : Nat) (r : Int) := repair x T (r+↑T-1) (target x T r)
def base (T : Nat) (r : Int) := r+↑T-224
def started (x : Row) (T : Nat) (r : Int) := view (run x T) (base T r)

theorem preserved (x : Row) (T : Nat) (r : Int) :
    ∀i≥r,mount x T r i=x i := by
  have a : ∀j>r+↑T-1,target x T r j=run x T j := fun _ h=>if_neg (by omega)
  exact fun i h=>(restore a).2 0 (Nat.zero_le _) i (by omega)

theorem rays (x : Row) (T : Nat) (r : Int) (u : Nat) (j : Int) (l : r+↑u≤j) :
    run (mount x T r) u j=run x u j :=
  light_cone (fun i a _=>preserved _ _ _ i (by omega))

theorem openMount (x : Row) (T : Nat) (r : Int) :
    Open id 0 (started (mount x T r) T r) true := by
  have a : ∀j>r+↑T-1,target x T r j=run x T j := fun _ h=>if_neg (by omega)
  intro k l
  rw [view,started,view,mount,(restore a).1,base,show site true=224 by rfl,
    target,if_pos (by omega)]
  congr 1;omega

theorem launch (x : Row) (T : Nat) (r : Int) :
    started (mount x T r) T r 224=run x T (r+↑T) := by
  rw [started,view,base,Int.sub_add_cancel]
  exact rays _ _ _ _ _ (Int.le_refl _)

def lowBound (T p : Nat) (r : Int) :=
  base T r-41082*(p:Int)-41082-↑(origin id 0 true (p+1))-↑T

theorem fail (x : Row) (T : Nat) (r : Int) (p : Nat) (l : 0<p) :
    ¬∀j≥lowBound T p r,Ruler.frame (mount x T r) p j=mount x T r j := by
  intro h
  apply witness (openMount x T r) p l
  intro j u
  rw [started,Ruler.frame,Fir.view_run,view,view,←Int.add_assoc]
  change Ruler.frame (run (mount x T r) T) p (base T r+j)=_
  rw [skew]
  exact light_cone (fun _ v _=>h _ (by unfold lowBound;omega))

def search (c : Clock) (T : Nat) (r : Int) (p : Nat) :=
  Odometer.first (Cycle.delta (mount c.x T r) c.d p) (c.d-lowBound T p r).toNat

theorem visible (c : Clock) (T : Nat) (r : Int) (p : Nat) (l : 0<p)
    (fixed : ∀i≥c.d,Ruler.frame (mount c.x T r) p i=mount c.x T r i) :
    let j := c.d-↑(search c T r p)
    Ruler.frame (mount c.x T r) p j≠mount c.x T r j := by
  intro j e
  have z : Cycle.delta (mount c.x T r) c.d p (search c T r p)=false := by
    unfold j at e
    rw [Cycle.delta,e,Bool.xor_self]
  obtain ⟨_,m,v⟩ := Odometer.first_spec (Cycle.delta (mount c.x T r) c.d p)
    (c.d-lowBound T p r).toNat
  have q : search c T r p=(c.d-lowBound T p r).toNat := v z
  apply fail c.x T r p l
  intro i h
  by_cases f : c.d≤i
  · exact fixed _ f
  have eq : Cycle.delta (mount c.x T r) c.d p (c.d-i).toNat=false := by
    by_cases u : (c.d-i).toNat<search c T r p
    · exact m _ u
    rw [show (c.d-i).toNat=search c T r p by omega]
    exact z
  rw [Cycle.delta,show c.d-↑(c.d-i).toNat=i by omega] at eq
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ eq

def clock (c : Clock) (T k : Nat) : Clock where
  x := mount c.x T (c.tap k)
  d := c.d
  P := c.P
  E := c.E
  B j := search c T (c.tap k) (c.P*2^j)
  H := by
    intro i h
    have l : c.tap k≤i := by unfold Clock.tap;omega
    rw [Ruler.same (preserved c.x T (c.tap k)) _ _ l,c.H i h,preserved c.x T _ _ l]
  L := by
    intro j
    apply visible c T _ _ (Nat.mul_pos c.positive (Nat.two_pow_pos _))
    intro i h
    have l : c.tap k≤i := by unfold Clock.tap;omega
    rw [Ruler.same (preserved c.x T (c.tap k)) _ _ l,preserved c.x T _ _ l]
    exact c.fixed _ i h

end Rule30.TrackChime.Switchback.Fork

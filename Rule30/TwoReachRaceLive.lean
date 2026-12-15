import Rule30.TwoReachRaceTrack

/-!
A finite blank-tail tape loaded with arbitrary arithmetic digits,
an elapsed phase, and a fixed positive budget. Its internal guarded
program selects the duration. No reloading occurs at the handoffs.
-/
namespace Rule30.Two.Reach.Race.Timed.Setup
open Feedback.Five
open Rotor.Front.Pair.Compass
open Guarded (Tile)
open Ruler (frame)
open Arrival (choose)

def slots (b : Setup) (n : Nat) := Arrival.size (b.mult*n)
def target (b : Setup) (z : Nat) := Arrival.seat false true false (b.phase z)
def span (b : Setup) (ds : List Tile) (n k : Nat) :=
  Velocity.width ds (b.slots n)+7567+b.depth k

def full (b : Setup) (ds : List Tile) (n z : Nat) :=
  Velocity.attach ds (Velocity.feed (b.slots n) (b.target z))

def tape (b : Setup) (ds : List Tile) (n k z : Nat) (q : Bool) : Row := fun i =>
  if i< -(b.span ds n k:Int) then false else b.full ds n z q i

def outlet (b : Setup) (ds : List Tile) (n : Nat) (x : Row) :=
  Velocity.station x ds (b.slots n)

section
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass
open Arrival (choose)

def window (b : Setup) (n k : Nat) := 143+940*b.slots n+7567+b.depth k
def land (b : Setup) (n : Nat) (x : Row) := checkpoint (Velocity.head x) (b.slots n)

variable {b : Setup} {x y : Row} {k z n : Nat}

theorem receive (p : 0<n) (s : Track x y (b.window n k))
    (l : LeftEq y (Velocity.feed (b.slots n) (b.target z))) (g : y 1=true) :
    Packed b (b.land n x) k z ∧
      Record (b.slots (choose (x 0) n)) (b.land n x) := by
  have u : 0<b.mult*n := Nat.mul_pos (DoubleTape.Receiver.Socket.Transfer.scale.pos _) p
  have pos : 0<b.slots n := by
    unfold slots
    generalize b.mult*n=t at *
    cases t <;> simp [Arrival.size] <;> omega
  have above : Track (Velocity.head x) (Velocity.head y) (940*b.slots n+7567+b.depth k) :=
    fun _ hi => Ruler.same s _ _ (by unfold window;omega)
  have eq (i : Int) (h : -(↑(7567+b.depth k:Nat):Int)≤i) : b.land n x i=b.land n y i :=
    Ruler.same above _ _ (by omega)
  have f := Velocity.route pos l g
  refine ⟨fun i lo h => (eq i lo).trans (f.2 i h),?_⟩
  rw [s 0 (by omega),show b.slots (choose (y 0) n)=Velocity.magnitude (y 0) (b.slots n) by
    cases y 0 <;> simp [choose,slots,Velocity.magnitude,Arrival.size]]
  exact f.1.copy fun i lo => eq i (by omega)
end

variable (b : Setup) (ds : List Tile) (n k z : Nat) (q : Bool)

theorem same (i : Int) (lo : -(b.span ds n k:Int)≤i) :
    b.tape ds n k z q i=b.full ds n z q i := if_neg (by omega)

theorem exterior (i : Int) (hi : i< -(b.span ds n k:Int) ∨ 1<i) :
    b.tape ds n k z q i=false := by
  rw [tape]
  split
  · rfl
  exact Velocity.blank _ _ _ _ (by omega)

theorem one (i : Int) :
    b.tape ds n k z false i≠b.tape ds n k z true i ↔ i=0 := by
  rw [tape,tape]
  split
  · simp;omega
  exact Velocity.switch _ _ _

theorem input : b.tape ds n k z q 0=q := by
  rw [same b ds n k z q _ (by omega)]
  simp [full,Velocity.attach,Velocity.wire]

theorem built (h : 0<n) :
    let x := b.tape ds n k z q
    let y := b.outlet ds n x
    Velocity.out x ds 0=Guarded.compute ds q ∧ Velocity.out x ds 1=true ∧
      Packed b y k z ∧ Record (b.slots (choose (Velocity.out x ds 0) n)) y := by
  let x := b.tape ds n k z q
  let y := b.full ds n z q
  obtain ⟨_,a,c,g⟩ := Velocity.next ds (Velocity.feed (b.slots n) (b.target z)) q
  have same : Track x y (Guarded.cells ds+b.window n k) := by
    rw [show Guarded.cells ds+b.window n k=b.span ds n k by unfold span window Velocity.width;omega]
    exact b.same ds n k z q
  have eq : Track (Velocity.out x ds) (Velocity.out y ds) (b.window n k) := same.after
  refine ⟨(eq 0 (by omega)).trans c,(eq 1 (by omega)).trans g,?_⟩
  have f := receive (z:=z) h eq a g
  rw [land,Velocity.align] at f
  exact f

theorem execute (h : 0<n) :
    let x := b.tape ds n k z q
    let y := b.outlet ds n x
    let c := choose (Guarded.compute ds q) n
    ∀ m, m≤c → Cycle b y k z c m := by
  obtain ⟨v,_,a,r⟩ := b.built ds n k z q h
  rw [v] at r
  exact fun _ le => a.cycle r le

end Rule30.Two.Reach.Race.Timed.Setup

import Rule30.TwoReachRaceRelayBank

/-!
The outgoing carry of the first bank is itself a guarded input.
Its lower continuation is arbitrary, so the whole chain is a
composable Tile. The shortest positive branch needs 568 slots.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay
open Feedback.Five
open Rotor.Front.Pair.Compass
open DoubleTape.Receiver.Socket
open Routing.Op (LeftEq Pins)

def slots (n : Nat) := Arrival.size (n+1)
def ticks (b : Setup) (n : Nat) := 78+820*slots n+(680+b.handoff)
def cells (b : Setup) (n : Nat) := 143+940*slots n+(7585+16*b.width)
def make (b : Setup) (n : Nat) (y : Row) := Velocity.feed (slots n) (socket b y)
def enter (n : Nat) (x : Row) := checkpoint (Velocity.head x) (slots n)
def act (b : Setup) (q : Bool) := !q && wrap b

def Event (b : Setup) (n : Nat) (x : Row) :=
  Velocity.observe x (slots n) ∧
  Transfer.Add (Arrival.inlet (enter n x)) b.width b.value (!x 0)

theorem positive (n : Nat) : 0<slots n := by change 0<568+576*n;omega

variable {b : Setup} {x y : Row} {n k : Nat}

theorem keep (p : Pins x k y) (v : Row) (o : Int) (t : Nat) (i : Int) (lo : o-k≤i) :
    FromRay.install v o t x i=FromRay.install v o t y i := by
  rw [FromRay.install,FromRay.install]
  split
  · exact Routing.Op.preserve (safe v o t) p _
      (by change -(↑(2*t+k:Nat):Int)≤_;omega) (by omega)
  rfl

theorem preserveSocket (b : Setup) (p : Pins x k y) :
    Pins (socket b x) (7585+16*b.width+k) (socket b y) := by
  have u : Pins (Rotor.Front.shift (body b x) 184)
      (18+16*b.width+k) (Rotor.Front.shift (body b y) 184) :=
    fun i lo _ => keep p b.bank b.start b.handoff _ (by unfold Setup.start Transfer.floorRay;omega)
  exact fun i lo _ => keep u _ _ _ i (by omega)

theorem preserveFeed (m : Nat) (pos : 0<m) (p : Pins x k y) :
    Pins (Velocity.feed m x) (143+940*m+k) (Velocity.feed m y) := by
  have v : Pins (fun j => Velocity.below m x (j-13))
      (940*m-13+k) (fun j => Velocity.below m y (j-13)) :=
    fun i lo _ => keep p _ ((-940:Int)*m) _ _ (by omega)
  exact fun i lo _ => keep v _ _ _ i (by omega)

theorem preserve (b : Setup) (n : Nat) (p : Pins x k y) :
    Pins (make b n x) (cells b n+k) (make b n y) := by
  rw [cells,Nat.add_assoc]
  exact preserveFeed _ (positive n) (preserveSocket b p)

theorem aligned (b : Setup) (n : Nat) (x : Row) :
    Guarded.after x (ticks b n) (cells b n)=sent b (enter n x) := by
  have e : enter n x=Guarded.after x (78+820*slots n) (143+940*slots n) := by
    rw [←Guarded.after_after]
    unfold enter checkpoint Velocity.head Guarded.after
    simp [Int.neg_mul]
  rw [ticks,cells,←Guarded.after_after,←e,sent,Arrival.inlet,
    ←Ruler.add,Rotor.Front.move]
  funext i
  rw [Guarded.after,Rotor.Front.shift,Rotor.Front.shift,Rotor.Front.shift]
  congr 1
  unfold Setup.start Transfer.floorRay
  omega

theorem send (l : LeftEq x (make b n y)) (g : x 1=true) :
    let z := Guarded.after x (ticks b n) (cells b n)
    Event b n x ∧ LeftEq z y ∧ z 0=act b (x 0) ∧ z 1=true := by
  have a : LeftEq x (Velocity.feed (slots n) (socket b y)) := l
  obtain ⟨f,h⟩ := Velocity.route (positive n) a g
  have r : Record (Arrival.size (Arrival.choose (x 0) (n+1))) (enter n x) := by
    rw [show Arrival.size (Arrival.choose (x 0) (n+1))=Velocity.magnitude (x 0) (slots n) by
      cases x 0 <;> rfl]
    exact f
  have zero : decide (Arrival.choose (x 0) (n+1)=0)=(!x 0) := by
    cases x 0 <;> simp [Arrival.choose]
  have i := bank h r
  have j := pass h r
  rw [zero] at i j
  dsimp only
  rw [aligned]
  exact ⟨⟨Velocity.all a g,i⟩,j⟩

def tile (b : Setup) (n : Nat) : Guarded.Tile where
  ticks := ticks b n
  cells := cells b n
  pos := by unfold cells;omega
  act := act b
  make := make b n
  Observed := Event b n
  preserve := preserve b n
  send := send

end Rule30.Two.Reach.Race.Timed.Relay

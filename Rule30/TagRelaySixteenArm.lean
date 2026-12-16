import Rule30.TagRelaySixteenCapture

/-! Install a receiver after a common phase-93 transmitter.
The installation uses the two clock wires already present on
the lane and the inverse western prefix of Holly Nine.Install. -/
namespace Rule30.TagRelay.Receiver
open HiddenTile
open Transit (Plan Sent)
open Ruler (frame)
open Rotor.Front.Pair.Compass (bit stock)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Fir (view)

variable {A : Type} {p : Plan A} {i : A} {n : Nat}
variable {r : Receiver} {x y b : Row}

def panel (r : Receiver) (y : Row) : Row := fun j =>
  if j<0 then r.bottom y j else r.calm.testBit j.toNat

def pair (p : Plan A) (n t : Nat) :=
  Birch.pair (stock (p.phase+t) (p.rail n-2)) (stock (p.phase+t) (p.rail n-1))

def aim (r : Receiver) (p : Plan A) (n : Nat) (y : Row) :=
  view (r.panel y) (↑r.width-p.rail n-↑(p.date n))

def arm (r : Receiver) (p : Plan A) (b : Row) (n : Nat) (y : Row) : Row := fun j =>
  if j<p.rail n-2 then
    Restart.under (pair p n) (p.rail n-2+↑(p.date n)) (p.date n) (r.aim p n y) j
  else b j

def Align (r : Receiver) := 2≤r.width ∧
  ∀j : Fin 2,r.calm.testBit (r.width-2+j.val)=bit (91+j.val)

def flight (r : Receiver) (p : Plan A) (n : Nat) := p.date n+r.ticks
def place (r : Receiver) (p : Plan A) (n : Nat) :=
  p.rail n-↑r.width+↑(r.flight p n)

private theorem wire (s : Sent p x n i) (t : Nat) (l : t≤p.date n) :
    Strip (frame x t) (p.rail n-2) 2 (pair p n t) := by
  intro k q
  rw [s.fence l (by omega) (by omega),pair]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero]
    exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  rw [show p.rail n-2+↑(1:Nat)=p.rail n-1 by omega]
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem install (s : Sent p x n i) (a : LeftEq x (r.arm p b n y)) (l : p.rail n≤0)
    (j : Int) (q : j<↑r.width-2) : p.port x n r.width j=r.panel y j := by
  have v := Restart.realized (x:=x) (t:=0) (d:=p.date n) (j:=p.rail n-2+↑(p.date n))
    (c:=pair p n) (y:=r.aim p n y) (by
      intro u m
      rw [run,a _ (by omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show p.rail n-2+↑(p.date n)-↑(p.date n)-↑(0:Nat)=p.rail n-2 by omega]
      exact wire s _ (by omega))
  rw [Nat.zero_add] at v
  rw [Plan.port,view,frame,v _ (by omega),aim,view]
  congr 1;omega

theorem prepared (s : Sent p x n i) (a : LeftEq x (r.arm p b n y)) (l : p.rail n≤0)
    (e : r.Align) : r.Set (p.port x n r.width) (p.offset i) := by
  refine ⟨s.contact _,?_⟩
  intro k q
  rw [Int.zero_add]
  by_cases h : k<r.width-2
  · rw [install s a l _ (by omega),panel,if_neg (by omega)]
    simp
  let j := k-(r.width-2)
  have w := e.2 ⟨j,by unfold j;omega⟩
  dsimp only at w
  rw [show r.width-2+j=k by unfold j;omega] at w
  rw [w,Plan.port,view,s.fence (Nat.le_refl _) (by omega) (by omega),stock]
  have := p.center
  have := e.1
  apply bit.same
  unfold Plan.rail Plan.date j
  omega

theorem receive (s : Sent p x n i) (a : LeftEq x (r.arm p b n y)) (l : p.rail n≤0)
    (e : r.Align) {h w v : Nat} (c : r.Calm h) (z : 9*p.offset i≤h)
    (g : r.Works (p.offset i) w v) :
    LeftEq (view (run x (r.flight p n)) (r.place p n)) y ∧
    Has (view (run x (r.flight p n)) (r.place p n)) 0 w v := by
  have b := (prepared s a l e).receive c z e.1 g (y:=y) (by
    intro j u
    rw [install s a l _ (by have := e.1;omega),panel,if_pos u])
  have q : frame (p.port x n r.width) r.ticks =
      view (run x (r.flight p n)) (r.place p n) := by
    funext j
    rw [Plan.port,Holly.Home.Nine.frameView,←Ruler.add,frame,view,place,flight]
    congr 1;omega
  rwa [q] at b

end Rule30.TagRelay.Receiver

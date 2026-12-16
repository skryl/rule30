import Rule30.PentaTollEastStrikeGridPairedPin
import Rule30.PentaTollEastStrikeGridEastLatch

/-! Install the new face in the ordinary Toll lane. At the tenth tick
either of its two messages can use the original Duet lower trace and
landing. The prior register changes only the incoming phase. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Paired
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (Held)
open Rule30.Packet (Has)
open Routing.Op (LeftEq Pins)
open Memory (stored)
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 750

variable {x y : Row} {q : Bool}

theorem Ready.pairs (h : Ready x q) {t : Nat} (a : t<314) :
    Strip (Ruler.frame x t) 0 2 (Duet.clock t) := by
  intro r l
  rw [Int.zero_add]
  by_cases b : t<10
  · have u := h.body.after (m:=2) t (by omega) r l
    rw [show (0:Int)+↑t+↑r=↑r+↑t by omega] at u
    rw [Ruler.frame,←u]
    exact before ⟨t,b⟩ ⟨r,l⟩
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
  rw [e,Ruler.add,((Holly.Home.Nine.Edge.begin h.started).advance
    (Duet.verified _)).2 u (by omega) r l,Duet.boundary _ _ _ (by omega) l]

theorem Ready.exposed (h : Ready x q) : Has (Ruler.frame x 314) 0 24 (Duet.message (input x q)) := by
  rw [show 314=10+304 by rfl,Ruler.add]
  exact ((Holly.Home.Nine.Edge.begin h.started).advance (Duet.verified _)).1

theorem Ready.lower (h : Ready x q) (a : LeftEq x (Duet.bottom y)) : LeftEq (Ruler.frame x 314) y := by
  have v := Restart.realized (x:=x) (t:=0) (d:=314) (j:=314) (c:=Duet.clock) (y:=Fir.view y (-314))
    (by intro r l;rw [run];exact a _ (by omega)) (by
      intro r l
      rw [Nat.zero_add,show (314:Int)-↑(314:Nat)-↑(0:Nat)=0 by decide]
      exact h.pairs l)
  intro j l
  rw [Ruler.frame,←Nat.zero_add 314,v _ (by omega),Fir.view]
  congr 1;omega

open HiddenTile.Holly.Home (rail low pulse Corridor)
open Rotor.Front.Pair.Compass (bit)
open Fir (view)

def panel (y : Row) : Row := fun j => if j<0 then Duet.bottom y j else face.testBit j.toNat
def target (n : Nat) (y : Row) := view (panel y) (426-rail n-↑(Holly.Home.date n))
def arm (n : Nat) (y : Row) : Row := fun j =>
  if j<rail n-2 then Restart.under (Holly.Home.pair n) (rail n-2+↑(Holly.Home.date n)) (Holly.Home.date n) (target n y) j else low j

def Loaded (x : Row) (n : Nat) (q : Bool) (y : Row) :=
  40≤n ∧ LeftEq x (arm n y) ∧ Strip x 0 308 (pulse (phase q))

variable {n : Nat}

theorem clear (h : Loaded x n q y) :
    Corridor x n (phase q) := by
  refine ⟨h.1,fun j => if j<rail n-2 then low j else x j,⟨?_,?_⟩,?_⟩
  · intro j l
    dsimp only
    rw [h.2.1 _ l,arm]
    split <;> rfl
  · intro k l
    dsimp only
    rw [if_neg (by unfold rail;omega)]
    exact h.2.2 k l
  intro j u
  exact (if_neg (by omega)).symm

theorem prepared (h : Loaded x n q y) (j : Int) (l : j<424) :
    sample x n j=panel y j := by
  have q := Restart.realized (x:=x) (t:=0) (d:=Holly.Home.date n) (j:=rail n-2+↑(Holly.Home.date n))
    (c:=Holly.Home.pair n) (y:=target n y) (by
      intro r p
      rw [run,h.2.1 _ (by unfold rail at *;omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show rail n-2+↑(Holly.Home.date n)-↑(Holly.Home.date n)-↑(0:Nat)=rail n-2 by omega]
      exact (clear h).pairs t (by omega))
  rw [Nat.zero_add] at q
  rw [sample,view,Ruler.frame,q _ (by omega),target,view]
  congr 1;omega

theorem set (h : Loaded x n q y) : Ready (sample x n) q := by
  have f : Has (sample x n) 0 426 face := by
    intro k l
    by_cases g : k<424
    · rw [prepared h _ (by omega),panel,if_neg (by omega)]
      simp
    rw [sample,view,(clear h).fence (Nat.le_refl _) (by omega) (by omega),
      Rotor.Front.Pair.Compass.stock,bit.same (j:=93-426+↑k) (by unfold rail Holly.Home.date;omega)]
    rcases (show k=424 ∨ k=425 by omega) with rfl|rfl <;> decide
  exact ⟨f,(clear h).contact⟩

theorem receive (h : Loaded x n q y) :
    LeftEq (port x n) y ∧ Has (port x n) 0 24 (Duet.message (input (sample x n) q)) := by
  refine ⟨(set h).lower ?_,(set h).exposed⟩
  intro j l
  rw [prepared h _ (by omega),panel,if_pos l]

open HiddenTile.Holly.Home (Launch batchSame outgoing cold)

def flight (y : Row) := Launch (arm 5752 (Holly.batch Duet.keys y))
def circuit (y : Row) := EastLatch.card.slot.load (Toll.gate (flight y))

theorem installed (h : Held x (circuit y) (stored q)) :
    Loaded (Holly.Home.start (drift x 10270 (-4740))) 5752 q (Holly.batch Duet.keys y) := by
  have v := egress (y:=flight y) (EastLatch.launch q h)
  rw [more] at v
  obtain ⟨u,z⟩ := Holly.Home.launch (y:=arm 5752 (Holly.batch Duet.keys y)) v
  have e : Holly.Home.label (seat (EastLatch.destination q))=phase q :=
    by cases q <;> decide
  rw [e] at z
  exact ⟨by decide,u,z⟩

theorem returned (h : Held x (circuit y) (stored q)) :
    Held (run x 69537) y
      (Duet.destination (symbol (value q (run x 69108 168) (run x 69116 165)))) := by
  obtain ⟨l,v⟩ := receive (installed h)
  have g := Duet.land (y:=y) ⟨l,v⟩
  rw [East.dock,East.address,input] at g
  simp only [Duet.first,Duet.second,Ruler.frame,drift,Fir.view_run,←run_add,Fir.view] at g
  exact g

theorem cleared (h : Held x (circuit y) (stored true)) : run x 69108 168=false := by
  have u := (clear (installed h)).contact
  rw [East.address] at u
  exact EastLatch.bypass u

theorem late (h : Held x (circuit y) (stored q)) :
    run x 69116 165=(!value q (run x 69108 168) (run x 69116 165)) := by
  have r := (set (installed h)).late
  rw [East.address] at r
  simp only [Duet.first,Duet.second,Ruler.frame,drift,Fir.view_run,←run_add,Fir.view] at r
  exact r

theorem neighbor (h : Held x (circuit y) (stored false))
    (l : run x 69108 169=false) : run x 69116 165=(!run x 69108 168) := by
  have r := (set (installed h)).neighbor
  rw [East.address] at r
  simp only [Duet.first,Duet.second,Ruler.frame,drift,Fir.view_run,←run_add,Fir.view] at r
  exact r l

theorem armSame {x y : Row} {i : Int} (n : Nat)
    (h : ∀k,i+833+9*↑n≤k → k<0 → x k=y k) :
    arm n x i=arm n y i := by
  rw [arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro j p _
    rw [target,target,view,view,panel,panel]
    split
    · rw [Duet.bottom,Duet.bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro t b c
      rw [view,view]
      apply h _ (by unfold rail at b;omega) (by omega)
    rfl
  rfl



theorem launchSame {x y : Row} {j : Int} (l : j<0)
    (h : ∀a,j+54527≤a → a<0 → x a=y a) : flight x j=flight y j := by
  rw [flight,flight,Launch,Launch]
  apply batchSame Holly.Home.send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q r
    apply batchSame Duet.keys Duet.shield r
    intro c d e
    rw [Duet.count] at d
    exact h c (by omega) e
  rfl

theorem supplyPins {x y : Row} {n : Nat} (g : Pins x n y) :
    Pins (circuit x) (69537+n) (circuit y) := by
  have z : Pins (flight x) (54527+n) (flight y) := by
    intro j l u
    exact launchSame u (fun i a b => g i (by omega) b)
  rw [show 69537+n=14912+(98+(54527+n)) by omega]
  exact EastLatch.card.slot.guard (gatePins z)

/-- The new face ends two cells west of the cone edge of the
first pickup. The second pickup need not agree between the two rows. -/
theorem front (x y : Row) :
    Pins (circuit x) 68942 (East.circuit false EastLatch.card.slot y) := by
  have s : Pins (flight x) 53932 (East.flight false y) := by
    intro j l u
    rw [flight,East.flight,Launch,Launch]
    apply batchSame Holly.Home.send outgoing u
    intro a b _
    change j+19*↑(25:Nat)≤a at b
    rw [cold,cold]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro t d _
      rw [view,view,arm,East.arm,if_neg (by unfold rail;omega),if_neg (by unfold rail;omega)]
    rfl
  exact EastLatch.card.slot.guard (gatePins s)

end Rule30.Penta.Toll.East.StrikeGrid.Paired

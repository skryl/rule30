import Rule30.BobbinLogicTailBoundaryPinProbe

/-! Finite ordinary-orbit replay of one supplied stream of command
bits. The first exceptional phase on the promise uses only the single
moving low gate. The initializer compiles the augmented execution and
is not a live FIFO. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps steps_add atTime run_eq)
set_option Elab.async false
set_option maxHeartbeats 2400000

def stock (a : Cell) : Nat → RingScan.Tape
  | 0 => fun _ => false
  | n+1 => BoundaryPin.slot a.1.pos (a.2.headD false) (stock (next a) n)

def boot (a : Cell) (n : Nat) := Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.seed (BoundaryPin.encode a.1.mode) (stock a n)
def size (n : Nat) := 108+783*n
def tape (a : Cell) (n : Nat) : RingScan.Tape :=
  fun j => if j<size n then boot a n j else false
def sample (a : Cell) (n j : Nat) :=
  Rule30.run (RingScan.row (tape a n)) (69+523*j) (-45-260*(j:Int))

theorem outside (a : Cell) (n j : Nat) (e : size n≤j) : tape a n j=false :=
  if_neg (Nat.not_lt_of_ge e)

private theorem clip (a : Cell) (n t j : Nat) (l : j<size n) :
    steps (tape a n) t j=steps (boot a n) t j := by
  induction t generalizing j with
  | zero => exact if_pos l
  | succ t ih =>
    match j with
    | 0 => exact ih _ l
    | 1 => rw [steps,steps,RingScan.push,RingScan.push,ih _ l,ih 0 (by omega)]
    | j+2 =>
      rw [steps,steps,RingScan.push,RingScan.push,ih _ l,ih (j+1) (by omega),ih j (by omega)]

theorem observe {a : Cell} {n : Nat} (q : ∀j,j<n → (run a j).2≠[])
    (j : Nat) (l : j<n) :
    (!sample a n j)=armed (run a j) := by
  let x := boot a n
  have e (i : Nat) (g : i≤n) :
      Placed (steps x (62+523*i)) (size i) (run a i) ∧
      drop (steps x (62+523*i)) (size i)=stock (run a i) (n-i) := by
    induction i with
    | zero =>
      rw [Nat.sub_zero]
      exact Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.start _ _
    | succ i ih =>
      obtain ⟨h,d⟩ := ih (by omega)
      rw [show n-i=(n-(i+1))+1 by omega,stock] at d
      obtain ⟨_,_,r,t⟩ := BoundaryPin.step (i:=(run a i).1.mode)
        _ (by unfold size;omega) h d
      rw [←steps_add] at r t
      rw [show 62+523*(i+1)=62+523*i+523 by omega,
        show size (i+1)=size i+783 by unfold size;omega,run.add]
      have w : (next (run a i)).1.mode=
          table (run a i).1.pos ((run a i).2.headD false) (run a i).1.mode := by
        have z := q i (by omega)
        generalize run a i=y at *
        obtain ⟨c,_|⟨b,u⟩⟩ := y
        · contradiction
        · rfl
      change Placed _ _ (next (run a i)) ∧ _
      unfold Placed
      rw [w]
      exact ⟨r,t⟩
  obtain ⟨h,d⟩ := e j (by omega)
  rw [show n-j=(n-(j+1))+1 by omega,stock] at d
  have r := (BoundaryPin.step (i:=(run a j).1.mode)
    _ (by unfold size;omega) h d).2.1
  have u : atTime (tape a n) (69+523*j) (size j+6)=steps x (62+523*j+7) (size j+6) := by
    rw [run_eq,clip _ _ _ _ (by unfold size;omega),show 69+523*j=62+523*j+7 by omega]
  simp only [atTime,Cascade.frame,Int.zero_add] at u
  rw [show (↑(69+523*j:Nat)-↑(size j+6:Nat):Int)= -45-260*(j:Int) by unfold size;omega] at u
  rw [sample,u,steps_add]
  exact r

theorem replay (k m : Nat) (r : m%5=3 ∨ m%5=4) :
    let x := init (5^k*m)
    let t := instant x k
    ∀j,j≤t → (samplePhase j ∧ sample (enter x) (t+1) j=false ↔ j=t) := by
  dsimp only
  intro j l
  have u := (firstHit k m (by omega)).2.1
  have a := observe (a:=enter (init (5^k*m))) (n:=instant (init (5^k*m)) k+1)
    (fun i h => live u i (by omega)) j (by omega)
  have b := matchFirst k m r j l
  rw [←a] at b
  simpa using b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin

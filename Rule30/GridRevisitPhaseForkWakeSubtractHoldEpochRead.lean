import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpoch

/-!
The first live zero test starts an arbitrary diagonal program at a
fixed place and time. Replacing the first test bit toggles the delayed
payload exactly when the replacement changes the bit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch
open HiddenTile.Relay (put)
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open Ruler (frame)
open LampStop.Borrow
open Dense (pivot mark clock)
open TrackSpool.Quotient.Delay
set_option maxHeartbeats 3500000

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool}

theorem west (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) :
    Time.west (frame (board x j p t v) (mark t)) (pivot j)=
      Time.west (Drum.western (pivot j) v) (pivot j) := by
  have e : Time.west (board x j p t v) (pivot j)=layer j t v := by
    funext i
    rw [Time.west,board,if_pos (by omega),show (pivot j-1-(pivot j-1-↑i)).toNat=i by omega]
  have a : LampStop.Octave.Half.Band.Idle (clock t) (board x j p t v) (pivot j) (mark t) :=
    fun i l=>(built h v).1 _ (by unfold date;omega)
  rw [Delay.physical a,e,layer,recover]

theorem data (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (n : Nat) :
    readAt (frame (board x j p t v) (mark t)) (pivot j-1) n=v n := by
  have z (i : Int) (l : i+↑n<pivot j) :
      run (frame (board x j p t v) (mark t)) n i=run (Drum.western (pivot j) v) n i := by
    apply light_cone
    intro a _ u
    have e := congrFun (west h v) (pivot j-1-a).toNat
    rw [Time.west,Time.west,show pivot j-1-↑(pivot j-1-a).toNat=a by omega] at e
    exact e
  rw [←Drum.west_read (pivot j) v n,readAt,readAt,z _ (by omega),z _ (by omega)]

theorem read (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (r : Int) :
    (∀n,readAt (load x j p t v r) (r-1) (mark t+n)=v n) ∧
    readAt (load x j p t v r) (r+1) (mark t)=(false,decide (0<k)) := by
  constructor
  · intro n
    rw [←data h v n]
    unfold load
    rw [readAt,readAt,Stream.shift,Stream.shift,Delay.later,Delay.later,offset]
    congr 2 <;> omega
  have z := countdown h v r (Nat.zero_le _)
  rw [date,site,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at z
  rw [readAt,show r+1-↑(mark t)-1=r-↑(mark t) by omega,
    show r+1-↑(mark t)=r-↑(mark t)+1 by omega,z.1,z.2]

theorem common (x y : Row) (j : Int) (p q t : Nat) (v : Tape) (r i : Int)
    (l : i<r-2*↑(mark t)) : load x j p t v r i=load y j q t v r i := by
  simp only [load,board,if_pos (show i+offset j t r<pivot j by unfold offset;omega)]

theorem east (v : Tape) (r i : Int) (l : j≤i+offset j t r) :
    load x j p t v r i=x (i+offset j t r) := by
  rw [load,board,if_neg (by unfold pivot;omega),Dense.east _ l]

theorem register (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (r : Int) :
    run (load x j p t v r) (mark t) (r-↑(mark t)+1)=decide (0<k) := by
  have z := (read h v r).2
  rw [readAt,show r+1-↑(mark t)=r-↑(mark t)+1 by omega] at z
  rw [Prod.mk.injEq] at z
  exact z.2

theorem change (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : Tape) (r : Int) (d : Bool) :
    let y := run (load x j p t v r) (mark t)
    let i := r-↑(mark t)+1
    run (put y i d) (272*k+14) (site r t k+15)=(c ^^ decide (0<k) ^^ d) := by
  let y := run (load x j p t v r) (mark t)
  let i := r-↑(mark t)+1
  have a := Lane.run_right (put y i d) y i (272*k+14)
    (fun j l _=>by rw [put,if_neg (by omega)])
  have e : y i=decide (0<k) := register h v r
  have f : run y (272*k+14) (i+↑(272*k+14:Nat))=c := by
    rw [show y=run (load x j p t v r) (mark t) by rfl,←run_add,←Nat.add_assoc,
      show i+↑(272*k+14:Nat)=site r t k+15 by unfold site i;omega]
    exact (payload h v r).2
  rw [f,e,show put y i d i=d by simp [put],
    show i+↑(272*k+14:Nat)=site r t k+15 by unfold site i;omega] at a
  exact (by decide : ∀a b c d : Bool,(a ^^ c)=(d ^^ b) → a=(c ^^ b ^^ d)) _ _ _ _ a

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch

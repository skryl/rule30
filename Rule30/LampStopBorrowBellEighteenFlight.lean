import Rule30.LampStopBorrowBellEighteenPort
import Rule30.LampStopBorrowToggleContactForkRun

/-!
An unbounded westward flight writes the stationary register.
The installation depends on the flight distance, never on the
computed bit. Before the arrival, neither the blank approach
nor its moving edge can fire the receiver.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen.Flight
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized)
open Toggle.Contact.Fork (drive Driven rim common delivered)
open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000

def prior : Nat → Nat → Bool
  | 0 => fun i=>(0x9018858:Nat).testBit (30-i)
  | r+1 => fun i=>(ladder (Toggle.Contact.Fork.pair (r+1)) (prior r) (i+1)).1

variable {u x : Row} {q r T : Nat} {p : Int}

private theorem previous (d : Strip u p 2 q)
    (h : ∀i : Nat,i<31 → run u 1 (p-↑i)=prior r i)
    (n : Nat) (l : n≤31) :
    (u (p-↑n),u (p-↑n+1))=ladder q (prior r) n := by
  induction n with
  | zero =>
    have a := d 0 (by decide)
    have b := d 1 (by decide)
    simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a b
    rw [Int.natCast_zero,Int.sub_zero,a,b,ladder]
  | succ n ih =>
    have g := ih (by omega)
    rw [ladder,←g,←h n (by omega),show p-↑(n+1:Nat)=p-↑n-1 by omega]
    simp [run,Rule30.step,localRule,HiddenTile.Station.prepend]

theorem earlier (d : Driven x T) (h : ∀i,i<7 → run x T i=launchPad i)
    (r : Nat) (l : r≤T) (i : Nat) (a : i<31) :
    run x (T-r) (7-↑r-↑i-1)=prior r i := by
  induction r generalizing i with
  | zero =>
    rw [Nat.sub_zero,Int.natCast_zero,Int.sub_zero,h _ (by omega),prior,
      show (7:Int)-↑i-1=6-↑i by omega]
    exact area _ a
  | succ r ih =>
    have q := previous (r:=r) (d (r+1) (by omega) l) (by
      intro j b
      rw [←run_add,show T-(r+1)+1=T-r by omega,
        show (7:Int)-↑(r+1:Nat)-↑j=7-↑r-↑j-1 by omega,ih (by omega) _ b])
      (i+1) (by omega)
    simp only [prior,←q,show (7:Int)-↑(r+1:Nat)-↑(i+1:Nat)=7-↑(r+1:Nat)-↑i-1 by omega]

private theorem absence : ∀r : Fin 15, 0<r.val →
    ¬∀j : Fin 7,prior r.val (30-r.val-j.val)=(0x37:Nat).testBit j.val := by decide +kernel

theorem short (d : Driven x T) (h : ∀i,i<7 → run x T i=launchPad i)
    (l : 0<r) (b : r<15) (a : r≤T) :
    ¬Stamp (run x (T-r)) := by
  intro m
  apply absence ⟨r,b⟩ l
  intro j
  simp only
  rw [←earlier d h _ a _ (by omega),
    show (7:Int)-↑r-↑(30-r-j.val:Nat)-1= -24+↑j.val by omega]
  exact (m j.val j.isLt).symm

def mount (x : Row) (k : Nat) : Row := fun i=>
  let T := Duet.Fork.date k
  if i<7-↑T then under (drive T) 7 T launchPad i else x i

theorem same (x : Row) (k : Nat) (i : Int) (l : 7-↑(Duet.Fork.date k)≤i) :
    mount x k i=x i := if_neg (by omega)

variable {k : Nat} {v : Bool}

theorem visible (x : Row) (k t : Nat) (i : Int)
    (l : 7-↑(Duet.Fork.date k)+↑t≤i) : run (mount x k) t i=run x t i := by
  have p := Ruler.same (same x k) t (i-↑t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at p

theorem applied (h : Driven x (Duet.Fork.date k)) :
    Driven (mount x k) (Duet.Fork.date k) := by
  intro r b g i a
  rw [visible _ _ _ _ (by omega)]
  exact h _ b g i a

theorem west (h : Driven x (Duet.Fork.date k)) :
    ∀i,i<7 → run (mount x k) (Duet.Fork.date k) i=launchPad i := by
  intro i l
  have p := realized (x:=mount x k) (y:=launchPad) (t:=0) (j:=7)
    (d:=Duet.Fork.date k) (c:=drive (Duet.Fork.date k))
    (fun i u=>by simp only [run,mount,if_pos u]) (by
      intro r a m b
      rw [frame,Nat.zero_add,drive,Int.natCast_zero,Int.sub_zero,
        show (7:Int)-↑(Duet.Fork.date k)+↑m+↑r=7-↑(Duet.Fork.date k-r:Nat)+↑m by omega]
      have g := applied h (Duet.Fork.date k-r) (by omega) (by omega) m b
      rwa [show Duet.Fork.date k-(Duet.Fork.date k-r)=r by omega] at g) i l
  rwa [Nat.zero_add] at p

theorem quiet (e : Center.Edge x (rim k)) (h : Driven x (Duet.Fork.date k))
    (t : Nat) (l : t<Duet.Fork.date k) : ¬High (run (mount x k) t) := by
  by_cases a : t+15≤Duet.Fork.date k
  · intro b
    have z := b.2
    rw [visible _ _ _ _ (by omega),(e.after t).2 _ (by unfold rim;omega)] at z
    contradiction
  have q := short (applied h) (west h) (r:=Duet.Fork.date k-t) (by omega)
    (by omega) (by omega)
  rw [show Duet.Fork.date k-(Duet.Fork.date k-t)=t by omega] at q
  exact fun g=>q g.1

def date (k : Nat) := Duet.Fork.date k+21

theorem land (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) :
    Fits (run (mount x k) (date k)) (board (Duet.Fork.rotate v k)) := by
  rw [date,run_add]
  exact enter (west (common e h)) ((visible _ _ _ _ (by omega)).trans (delivered h))

theorem high (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) (t : Nat) :
    High (run (mount x k) t) ↔ (∃n : Nat,t=date k+18*n) ∧ Duet.Fork.rotate v k=true := by
  have p := common e h
  by_cases l : t<Duet.Fork.date k
  · constructor
    · exact fun g=>False.elim (quiet e p _ l g)
    rintro ⟨⟨n,a⟩,_⟩
    unfold date at a
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show Duet.Fork.date k≤t by omega)
  rw [run_add,signal (west p) ((visible _ _ _ _ (by omega)).trans (delivered h))]
  simp [date,Nat.add_assoc]

theorem tail (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) :
    Carrier.Alike (mount x k) (exterior (phase (date k))) (radius (date k)) :=
  uniform (land e h)

end Rule30.LampStop.Borrow.Bell.Eighteen.Flight

import Rule30.CompassBellApertureSevenSlice
import Rule30.CompassBellApertureSevenDuetTable

/-!
A fixed 22-cell patch with two literal inputs selects four distinct
arrival times. At an earlier, common tick, sites 15 and 16 contain
the equality bit and the original first bit. Either input can be
reconstructed from that pair.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet
open FeedRail

def patch (a b : Bool) : Row := fun i =>
  if i=2 then a else if i=15 then b else
  if 1≤i ∧ i≤22 then (0x1fb80d:Nat).testBit (i-1).toNat else wall 0 i

def flight (n : Nat) (a b : Bool) := shift (15*(n+7)) (patch a b)
def atA (n : Nat) : Int := 15*n+107
def atB (n : Nat) : Int := 15*n+120

theorem literal (n : Nat) (a b : Bool) :
    flight n a b (atA n)=a ∧ flight n a b (atB n)=b := by
  simp only [flight,shift,patch,show atA n-↑(15*(n+7):Nat)=2 by unfold atA;omega,
    show atB n-↑(15*(n+7):Nat)=15 by unfold atB;omega]
  decide +revert

theorem fixed (n : Nat) (a b : Bool) (i : Int) (p : i≠atA n) (q : i≠atB n) :
    flight n a b i=flight n false false i := by
  unfold atA at p;unfold atB at q
  simp only [flight,shift,patch,if_neg (show i-↑(15*(n+7):Nat)≠2 by omega),
    if_neg (show i-↑(15*(n+7):Nat)≠15 by omega)]

theorem outside (n : Nat) (a b : Bool) (i : Int) (h : i≤15*n+105 ∨ 15*n+127<i) :
    flight n a b i=wall 0 i := by
  rw [flight,shift,patch,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    wall,wall,show (i-↑(15*(n+7):Nat))%15=i%15 by omega]

def advance (a : Bool) : Nat := if a then 4 else 3
def rounds (a b : Bool) : Nat :=
  if a then if b then 96 else 80 else if b then 69 else 72
def launch (a b : Bool) := shift (15*advance a) (patch a b)
def arrival (a b : Bool) : Nat :=
  if a then if b then 882 else 770 else if b then 763 else 784
def margin (a b : Bool) : Nat := if a && b then 3 else 1
def ticks (a b : Bool) : Nat :=
  if a then if b then 54 else 26 else if b then 33 else 12
def time (n : Nat) := 726+70*n

theorem ready (a b : Bool) : Stable (launch a b) := by
  intro i h
  rw [launch,shift,patch,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    wall,wall,show (i-↑(15*advance a:Nat))%15=i%15 by omega]

set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

theorem departure (a b : Bool) :
    journey (rounds a b) (capture (launch a b) (38+7*rounds a b))=true := by
  cases a <;> cases b <;> decide +kernel

theorem sliced (a b : Bool) :
    sliceCheck (margin a b) (ticks a b) (span a b) (word a b)=true := by
  cases a <;> cases b <;> decide +kernel

theorem natural (n : Nat) (a b : Bool) :
    First (flight n a b) (arrival a b+70*n) := by
  have h := transmit (ready a b) (departure a b) (n+7-advance a)
  rw [launch,←shifts,←Nat.left_distrib,
    show advance a+(n+7-advance a)=n+7 by cases a <;> simp [advance] <;> omega,
    show 7*rounds a b+70*(n+7-advance a)=arrival a b+70*n by
      cases a <;> cases b <;> simp [advance,rounds,arrival] <;> omega] at h
  exact h

theorem information (n : Nat) (a b : Bool) :
    (∀ i<time n,¬alarm.fires (run (flight n a b) i)) ∧
    Prefix (run (flight n a b) (time n)) (span a b) (word a b) := by
  let k := n+7-advance a-margin a b
  have h := transit (ready a b) (departure a b) k (margin a b)
  rw [launch,←shifts,←Nat.left_distrib,
    show advance a+(k+margin a b)=n+7 by
      unfold k;cases a <;> cases b <;> simp [advance,margin] <;> omega] at h
  have l : time n<arrival a b+70*n := by
    cases a <;> cases b <;> simp [time,arrival] <;> omega
  have q := fun i u => (natural n a b).2 i (Nat.lt_trans u l)
  refine ⟨q,?_⟩
  have e : time n=7*rounds a b+70*k+ticks a b := by
    unfold k;cases a <;> cases b <;> simp [time,advance,margin,ticks,rounds] <;> omega
  rw [e] at q ⊢
  exact h.slice q (sliced a b)

theorem generated (n : Nat) (a b : Bool) :
    run (flight n a b) (time n) 15=first a b ∧
    run (flight n a b) (time n) 16=second a b := by
  have z := (information n a b).2
  refine ⟨(z 14 (by cases a <;> cases b <;> decide)).trans ?_,
    (z 15 (by cases a <;> cases b <;> decide)).trans ?_⟩
  all_goals cases a <;> cases b <;> decide +kernel

def recover (u v : Bool) := (v,decide (u=v))

theorem inverse (a b : Bool) : recover (first a b) (second a b)=(a,b) := by
  cases a <;> cases b <;> decide

theorem full (u v : Bool) :
    first (recover u v).1 (recover u v).2=u ∧ second (recover u v).1 (recover u v).2=v := by
  cases u <;> cases v <;> decide

end Rule30.Watched.Control.Seven.Edge.Duet

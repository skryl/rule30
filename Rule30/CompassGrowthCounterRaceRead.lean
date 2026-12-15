import Rule30.CompassGrowthCounterRaceFields

/-!
Search outwards from a fixed anchor until the first mismatch on both
sides. A partial read returns none, never an incorrect configuration.
No input lengths or age are supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit)

def outsideAt (z : Row) (p j : Int) := decide (z j≠bit (p+j))
def edgeAt (v : Nat → Bool) (d : Nat) : Option Nat :=
  let i := Odometer.first v d
  if v i then some i else none

theorem firstAt {v : Nat → Bool} {n : Nat} (a : v n=true) (b : ∀ i<n,v i=false) (d : Nat) :
    edgeAt v d=if n≤d then some n else none := by
  obtain ⟨l,t,m⟩ := Odometer.first_spec v d
  have g : Odometer.first v d≤n := by
    apply Nat.le_of_not_gt
    intro h
    have f : v n=false := t _ (by omega)
    rw [a] at f;contradiction
  rw [edgeAt]
  by_cases h : Odometer.first v d=n
  · rw [if_pos (by omega : n≤d),h,a,if_pos rfl]
  have k := b (Odometer.first v d) (by omega)
  have e := m k
  rw [k,if_neg (by decide),if_neg (by omega)]

def bounds (z : Row) (p o : Int) (d : Nat) : Option (Int × Int) := do
  let l ← edgeAt (fun i => outsideAt z p (o-↑i)) d
  let r ← edgeAt (fun i => outsideAt z p (o+↑i)) d
  return (o-↑l,o+↑r)

theorem Span.seek {z : Row} {p o l r : Int} (a : Span z p l r) (u : l<o) (v : o<r)
    (d : Nat) :
    bounds z p o d=if o-↑d≤l ∧ r≤o+↑d then some (l,r) else none := by
  have b : outsideAt z p (o-↑(o-l).toNat)=true := by
    rw [show o-↑(o-l).toNat=l by omega,outsideAt,decide_eq_true a.low]
  have c : outsideAt z p (o+↑(r-o).toNat)=true := by
    rw [show o+↑(r-o).toNat=r by omega,outsideAt,decide_eq_true a.high]
  have e := firstAt (v:=fun i => outsideAt z p (o-↑i)) b
    (fun i h => by simp [outsideAt,a.wall (o-↑i) (by omega) (by omega)]) d
  have f := firstAt (v:=fun i => outsideAt z p (o+↑i)) c
    (fun i h => by simp [outsideAt,a.wall (o+↑i) (by omega) (by omega)]) d
  rw [bounds,e,f]
  by_cases m : (o-l).toNat≤d
  · rw [if_pos m]
    by_cases n : (r-o).toNat≤d
    · rw [if_pos n,if_pos (by omega)]
      change some (o-↑(o-l).toNat,o+↑(r-o).toNat)=some (l,r)
      rw [show o-↑(o-l).toNat=l by omega,show o+↑(r-o).toNat=r by omega]
    rw [if_neg n,if_neg (by omega)]
    rfl
  rw [if_neg m,if_neg (show ¬(o-↑d≤l ∧ r≤o+↑d) by omega)]
  rfl

def read (z : Row) (d : Nat) : Option State :=
  match labelAt z with
  | .testY => (bounds z 12 0 d).map fun (l,r) =>
      initial ((-44-l).toNat/286) ((r-14).toNat/143)
  | .testX => (bounds z 25 0 d).map fun (l,r) =>
      other ((-18-l).toNat/286) ((r-1).toNat/143-1)
  | .stop => (bounds z 25 0 d).map fun (l,_) => done ((-18-l).toNat/286)
  | .refund => (bounds z 12 12 d).map fun (_,r) => refund ((r+13).toNat/143-1)
  | .grow _ => none

variable {x y i : Nat}

theorem readY (a : i≤x) (b : i≤y) (d : Nat) :
    read (run (seed x y) (286*i)) d=
      if 44+286*(x-i)≤d ∧ 14+143*(y-i)≤d then some (initial (x-i) (y-i)) else none := by
  have q := frontY a b
  rw [read,q.markY (by omega) (by omega)]
  dsimp only
  rw [q.seek (by omega) (by omega)]
  split
  · rw [if_pos (by omega)]
    dsimp only [Option.map]
    congr 2 <;> omega
  rw [if_neg (by omega)]
  rfl

theorem readX (a : i≤x) (b : i<y) (d : Nat) :
    read (run (seed x y) (286*i+26)) d=
      if 18+286*(x-i)≤d ∧ 1+143*(y-i)≤d then some (other (x-i) (y-i-1)) else none := by
  have q := frontX a (Nat.le_of_lt b)
  rw [read,q.markX (by omega) (by omega)]
  dsimp only
  rw [q.seek (by omega) (by omega)]
  split
  · rw [if_pos (by omega)]
    dsimp only [Option.map]
    congr 2 <;> omega
  rw [if_neg (by omega)]
  rfl

theorem readHalt (h : y≤x) (d : Nat) :
    read (run (seed x y) (due y)) d=
      if 18+286*(x-y)≤d then some (done (x-y)) else none := by
  have q := frontX h (Nat.le_refl _)
  rw [show (1:Int)+143*↑(y-y:Nat)=1 by omega] at q
  rw [due,read,q.markHalt (by omega)]
  dsimp only
  rw [q.seek (by omega) (by omega)]
  split
  · rw [if_pos (by omega)]
    dsimp only [Option.map]
    congr 2
    omega
  rw [if_neg (by omega)]
  rfl

theorem readPay (h : x<y) (d : Nat) :
    read (run (seed x y) (change x)) d=
      if 143*(y-x)≤d+25 then some (refund (y-x-1)) else none := by
  rw [read,marker h]
  dsimp only
  rw [(residual h).seek (by omega) (by omega)]
  split
  · rw [if_pos (by omega)]
    dsimp only [Option.map]
    congr 2
    omega
  rw [if_neg (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race

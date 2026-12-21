import Rule30.BobbinRelayRailTwinQuartetPin
import Rule30.BobbinRelayRailTwinQuartetStart

/-! A positive two-site input per instruction. All values on the
infinite program can be chosen independently. A periodic suffix
of the program gives a literal periodic suffix of the initial row. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stream
open Op (swap turn)
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 1800

abbrev Bits := Nat → Bool
def last : List Op := [swap,turn,swap,turn]

def cards (f : Bits) (k : Nat) : Stream.Program := fun m =>
  match m%6 with
  | 0 => front (f (k+m/6))
  | 1 => back
  | 2 | 4 => swap.card
  | _ => turn.card

def stock (f : Bits) (k r : Nat) := deck (cards f k) 0 r

theorem peel (f : Bits) (k : Nat) :
    cards f k=put (front (f k)) (put back (prepend last (cards f (k+1)))) := by
  funext m
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | m+6 =>
    change cards f k (m+6)=cards f (k+1) m
    rw [cards,cards,show (m+6)%6=m%6 by omega,show k+(m+6)/6=k+1+m/6 by omega]

theorem nextStock (f : Bits) (k : Nat) :
    stock f k 0=(front (f k)).slot (back.slot (load last (stock f (k+1) 0))) := by
  unfold stock
  rw [peel f k,put_slot,put_slot,preload]

theorem put_raw (g : Card) (f : Stream.Program) (r : Nat) :
    deck (put g f) 0 r=Rec.concat (g.raw r) g.span (deck f 0 ((g.time+r)%15)) := by
  rw [Stream.expose,put_tail]
  rfl

def block (b : Bool) (s : Tape) :=
  Rec.concat ((front b).raw 6) 512
    (Rec.concat (back.raw 6) 1524
      (Rec.concat (swap.card.raw 14) 60
        (Rec.concat (turn.card.raw 14) 235
          (Rec.concat (swap.card.raw 10) 60
            (Rec.concat (turn.card.raw 10) 235 s)))))

theorem layout (f : Bits) (k : Nat) : stock f k 6=block (f k) (stock f (k+1) 6) := by
  unfold stock
  rw [peel f k,last,prepend,prepend,prepend,prepend,prepend,
    put_raw,put_raw,put_raw,put_raw,put_raw,put_raw,block,
    show ((front (f k)).time+6)%15=6 by cases f k <;> rfl,
    show (back.time+6)%15=14 by rfl,
    show (swap.card.time+14)%15=14 by rfl,
    show (turn.card.time+14)%15=10 by rfl,
    show (swap.card.time+10)%15=10 by rfl,
    show (turn.card.time+10)%15=6 by rfl]
  rfl

theorem later (f : Bits) (k : Nat) :
    drop (stock f k 6) 2626=stock f (k+1) 6 := by
  rw [layout,block,show 2626=512+(1524+(60+(235+(60+235)))) by rfl,
    Rec.split,Rec.tail,Rec.split,Rec.tail,Rec.split,Rec.tail,Rec.split,Rec.tail,
    Rec.split,Rec.tail,Rec.tail]

theorem constant (f : Bits) (k i : Nat) (l : i<2626) :
    stock f k 6 i=if i=222 ∨ i=225 then f k else block false (fun _=>false) i := by
  rw [layout]
  by_cases h : i<512
  · rw [block,block,Rec.concat,if_pos h,Rec.concat,if_pos h,stored _ _ h,stored _ _ h,
      wires,wires]
    split <;> rfl
  rw [if_neg (by omega)]
  unfold block
  simp only [Rec.concat,if_neg h,if_pos (show i-512-1524-60-235-60<235 by omega)]

def seed (f : Bits) (a b : Bool) := Stream.start (cards f 0) a b
def atRay (k : Nat) := 1223+2626*k
def time (k : Nat) := 891+1965*k

theorem prewritten (f : Bits) (a b : Bool) (k : Nat) :
    drop (seed f a b) (atRay k)=stock f k 6 := by
  induction k with
  | zero => exact Stream.initial _ a b
  | succ k ih =>
    rw [show atRay (k+1)=atRay k+2626 by unfold atRay;omega,Rec.split,ih,later]

theorem projection (f : Bits) (a b : Bool) (k i : Nat) (l : i<2626) :
    seed f a b (atRay k+i) =
      if i=222 ∨ i=225 then f k else block false (fun _=>false) i := by
  exact (congrFun (prewritten f a b k) i).trans (constant f k i l)

theorem periodic (f : Bits) (a b : Bool) (k p : Nat) (h : ∀j,k≤j → f (j+p)=f j) :
    ∀i,atRay k≤i → seed f a b (i+2626*p)=seed f a b i := by
  intro i l
  let m := (i-1223)/2626
  let r := (i-1223)%2626
  have u : r<2626 := by unfold r;omega
  have e : atRay m+r=i := by unfold atRay at *;unfold m r;omega
  have d : atRay (m+p)+r=i+2626*p := by unfold atRay at *;omega
  have q := projection f a b (m+p) r u
  rw [d,h _ (by unfold atRay at *;omega),←projection f a b m r u,e] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive

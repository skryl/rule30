import Rule30.BobbinLogicTailPrimeEpochTurnAction

/-!
A weighted pulse count controls how many times the 17-ray plate
returns. The passive word 1410 transforms its fence into a two-step
release. At the last visit the live register receives two additional
complete 24-tick instructions on the same rays as all earlier beats.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (alt alt_zero alt_next)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 2048

variable {x s : Tape} {n i j : Nat} {b : Bool}

def supply (b : Bool) (s : Tape) := tape [1,4,1,0] (reserve 6 (stock b s))
def marker := digits "200202012200212212120202021222021220212"

private def route : List Hop := [
  ⟨1,[],digits "2002020001220200202020202020202"⟩,
  ⟨3,[(14,digits "22120121220122021201221201220202020122120"),
       (14,digits "1212120202001212120202001220202020202020202122012122"),
       (14,digits "0122012212000122012212000122012212002020122012200012200121212121212")],
     digits "2002122000212212002122121220002020122012"⟩,
  ⟨1,[],digits "2002122000212212012120202012201220021221212"⟩,
  ⟨1,[],marker⟩]

theorem panel : Trio.Panel fence marker (tape [1,4,1,0]) 116 6 := by
  have h : valid marker fence [1,4,1,0] route=true := by decide +kernel
  exact Prime.verify h

def first (b : Bool) :=
  digits (if b then "020212002122220122202001" else "002020122012122121222202")
def second (b : Bool) :=
  digits (if b then "212200121202001212020000" else "121220212122202121222020")
def last (b : Bool) := digits (if b then "21" else "12")
def post (b : Bool) := second b++last b
def finish (b : Bool) := first b++post b

theorem piece (b : Bool) :
    Crystal.Piece marker (finish b) 17 (plate b) := by
  cases b <;> exact Crystal.piece (l:=15) (by decide) (by decide +kernel)

theorem returns (q : Distance x n (2*i)) (d : drop x n=stock b s) (l : j≤i) :
    drop (steps x (24*j)) n=stock (alt b j) (data b s j) := by
  induction j with
  | zero => rw [alt_zero];exact d
  | succ j ih =>
    have v : Distance (steps x (24*j)) n 2 := by
      rw [show 2*i=2*j+(2+(2*i-2*(j+1))) by omega] at q
      rw [show 24*j=12*(2*j) by omega]
      exact q.split.2.split.1
    have u : trace (steps (steps x (24*j)) 24) n 24=stack 2 := v
    rw [Nat.mul_succ,steps_add,Repeat.before,u,ih (by omega),full,alt_next,data]

/-- The input count may be arbitrarily large. Its parity determines
which complete release reaches the register. -/
theorem contact (hn : 2≤n) (h : Future x n ((stack (2*i)).reverse++fence))
    (d : drop x n=supply b s) :
    (∀j≤i,drop (steps x (72+24*j)) (n+133)=data b s j) ∧
    Future (steps x (72+24*i)) (n+133) (finish (alt b i)) := by
  obtain ⟨a,f⟩ := Live.split h
  rw [At,stack,train_size] at a
  rw [stack,train_size] at f
  have e : drop x n=tape [1,4,1,0] (reserve 6 (stock b s)) := d
  obtain ⟨p,q,r⟩ := Weight.Six.carry panel hn a ⟨f⟩ e
  rw [show 12*(2*i)=24*i by omega] at q
  have z (j : Nat) (l : j≤i) :
      drop (steps x (72+24*j)) (n+116)=stock (alt b j) (data b s j) := by
    rw [steps_add]
    exact returns p r l
  rw [show n+133=n+116+17 by omega]
  constructor
  · intro j l
    rw [Rec.split,z j l,stock,Rec.tail]
  apply piece _ (by omega) _ (Stage.unpack (z i (by omega))).1
  rw [steps_add]
  exact q.future

def load (b : Bool) (s : Tape) := fillTrace (first b).reverse s
def run (b : Bool) (s : Tape) := fillTrace (second b).reverse s
def sense (b : Bool) (s : Tape) := fillTrace (last b).reverse s
def result (b : Bool) (s : Tape) (i : Nat) :=
  run (alt b i) (load (alt b i) (data b s i))

theorem pass (h : Future x n (finish b)) :
    drop (steps x 24) n=load b (drop x n) ∧ Future (steps x 24) n (post b) := by
  obtain ⟨p,q⟩ := divide h
  rw [Future,show (first b).length=24 by cases b <;> rfl] at p
  rw [show (first b).length=24 by cases b <;> rfl] at q
  exact ⟨by rw [Repeat.before,p,load],q⟩

theorem execute (h : Future x n (post b)) :
    drop (steps x 2) n=sense b (drop x n) ∧
    drop (steps x 24) n=run b (drop x n) ∧
    drop (steps x 26) n=sense b (drop (steps x 24) n) := by
  obtain ⟨p,q⟩ := divide h
  have r := p
  rw [Future,show (second b).length=24 by cases b <;> rfl] at p
  rw [show (second b).length=24 by cases b <;> rfl] at q
  have z : trace (steps (steps x 24) 2) n 2=(last b).reverse := by
    rw [Future,show (last b).length=2 by cases b <;> rfl] at q
    exact q
  rw [show second b=last b++(second b).drop 2 by cases b <;> rfl] at r
  have v := (divide r).1
  rw [Future,show (last b).length=2 by cases b <;> rfl] at v
  exact ⟨by rw [Repeat.before,v,sense],by rw [Repeat.before,p,run],
    by rw [show 26=24+2 by rfl,steps_add,Repeat.before,z,sense]⟩

end Field.Pair.Prime.Epoch.Half.Memory.Turn.Splice
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

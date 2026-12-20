import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A three-cell spacetime output. Every positive count gives three lows. At the first zero pulse these cells jointly carry both data bits and a separate strobe. The output is part of the leading record of every next command.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

variable {x s : Tape} {n i j k : Nat} {p : Bits}

private theorem inspect {u v : Trace} {r t w : Nat} {b : Bool}
    (hn : 2≤n) (d : Window x n (r+2) w.testBit) (h : Mark x n u) (l : 4≤u.length)
    (g : examine r w [] u v=true) (e : (v[t]?).map Carry.bit=some b) :
    steps x t (n+r+1)=b := by
  rw [past_irrelevant l _ _ _ (trace x n 4)] at g
  have z : Mark x (n+r+1+1) v := by
    rw [show n+r+1+1=n+(r+2) by omega]
    exact ⟨examine_ok (n:=n) (l:=r) hn d rfl h.future g⟩
  cases h₀ : v[t]? with
  | none => rw [h₀] at e;contradiction
  | some c =>
    rw [h₀] at e
    exact (extract z t h₀).trans (Option.some.inj e)

def second : Bits → Trace
  | (false,false) => digits "2020212121222201"
  | (false,true) => digits "2020212121222021"
  | (true,false) => digits "2020212121212122"
  | (true,true) => digits "2020212002121222"

theorem State.messages (a : Key) (hn : 2≤n) (h : State x n i p) (d : drop x n=a.load s) :
    steps x 13 (n+10)=(decide (i=0) && !p.2) ∧
    steps x 15 (n+11)=(decide (i=0) && p.1) ∧ probe x n=decide (i=0) := by
  have q : Window x n 12 (Nat.testBit 0xe28) := by
    have w : ∃u,a.word=false::u := by
      have g := a.footprint
      unfold Key.word at *
      cases e : recipe a.index with
      | nil => rw [e] at g;contradiction
      | cons b t => cases b <;> exact ⟨_,rfl⟩
    obtain ⟨u,e⟩ := w
    rw [Key.load,e,prefixTape] at d
    obtain ⟨v,_⟩ := Stage.unpack d
    have m : ∀j : Fin 12,(Field.raw false).testBit j.val=Nat.testBit 0xe28 j.val := by
      decide +kernel
    exact fun j hj => (v j (by change j<14;omega)).trans (m ⟨j,hj⟩)
  refine ⟨?_,?_,h.zero hn (a.open d)⟩
  · cases i with
    | zero =>
      obtain ⟨b,c⟩ := p
      exact inspect (r:=9) (v:=early (b,c)) (w:=0x628) hn (a.open d)
        (show Mark x n (label (b,c)) from h.launch)
        (by cases b <;> cases c <;> decide)
        (by cases b <;> cases c <;> decide +kernel) (by cases b <;> cases c <;> rfl)
    | succ i =>
      have z : Distance x n 1 := by
        rw [show i+1=1+i by omega] at h
        exact h.initial.split.1
      exact inspect (r:=9) (v:=digits "21212222120021") (w:=0x628) hn (a.open d)
        ⟨z.future⟩ (by decide) (by decide +kernel) rfl
  · cases i with
    | zero =>
      obtain ⟨b,c⟩ := p
      exact inspect (r:=10) (v:=second (b,c)) hn q
        (show Mark x n (label (b,c)) from h.launch)
        (by cases b <;> cases c <;> decide)
        (by cases b <;> cases c <;> decide +kernel) (by cases b <;> cases c <;> rfl)
    | succ i =>
      have z : Distance x n 1 := by
        rw [show i+1=1+i by omega] at h
        exact h.initial.split.1
      exact inspect (r:=10) (v:=digits "2020212121222020") hn q
        ⟨z.future⟩ (by decide) (by decide +kernel) rfl

theorem emit (a : Program) (p : Bits) (j k : Nat) (h : k≤date a p j) :
    let y := row (board a p)
    let z := decide (k=date a p j)
    let q := pair a p j
    let r := site j k
    Rule30.run y (75+12*k) (r-2)=(z && !q.2) ∧
    Rule30.run y (77+12*k) (r-1)=(z && q.1) ∧
    Rule30.run y (77+12*k) r=z := by
  obtain ⟨m,d,f⟩ := arrival a p j k h
  rw [ready a j] at d
  obtain ⟨c,b,_⟩ := m.messages _ (by unfold ray;omega) d
  rw [←steps_add,←run_eq] at c b
  simp only [atTime,Cascade.frame,Int.zero_add,
    show date a p j-k=0 ↔ k=date a p j by omega] at c b
  rw [show 62+12*k+13=75+12*k by omega,
    show (↑(75+12*k:Nat)-↑(ray j+10:Nat):Int)=site j k-2 by unfold site ray;omega] at c
  rw [show 62+12*k+15=77+12*k by omega,
    show (↑(77+12*k:Nat)-↑(ray j+11:Nat):Int)=site j k-1 by unfold site ray;omega] at b
  exact ⟨c,b,f⟩

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

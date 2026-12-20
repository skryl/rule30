import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterLive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The first eleven rays common to the 162 instructions also expose an exact zero flag. They leave the pair and the count available to the same command.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

variable {x s : Tape} {n i : Nat} {p : Bits}

def probe (x : Tape) (n : Nat) := steps x 15 (n+10)
def Open (x : Tape) (n : Nat) := Window x n 11 (Nat.testBit 0x628)

private theorem see {u v : Trace} {q : Carry}
    (hn : 2≤n) (d : Open x n) (h : Mark x n u) (l : 4≤u.length)
    (g : examine 9 0x628 [] u v=true) (e : v[15]?=some q) : probe x n=q.bit := by
  rw [past_irrelevant l _ _ _ (trace x n 4)] at g
  have z : Mark x (n+10+1) v := ⟨examine_ok hn d rfl h.future g⟩
  exact extract z 15 e

def early : Bits → Trace
  | (false,false) => digits "2121222212000202"
  | (false,true) => digits "2121222212002122"
  | (true,false) => digits "2121222212122202"
  | (true,true) => digits "2121222012212002"

theorem State.zero (hn : 2≤n) (h : State x n i p) (d : Open x n) :
    probe x n=decide (i=0) := by
  obtain ⟨b,c⟩ := p
  cases i with
  | zero =>
    exact see (q:=hot) (v:=early (b,c)) hn d (show Mark x n (label (b,c)) from h.launch)
      (by cases b <;> cases c <;> decide)
      (by cases b <;> cases c <;> decide +kernel) (by cases b <;> cases c <;> rfl)
  | succ i =>
    have z : Distance x n 1 := by
      rw [show i+1=1+i by omega] at h
      exact h.initial.split.1
    exact see (q:=warm) (v:=digits "2121222212002121") hn d ⟨z.future⟩
      (by decide) (by decide +kernel) rfl

theorem opens (d : drop x n=prefixTape [false] s) : Open x n := by
  obtain ⟨w,_⟩ := Stage.unpack d
  have e : ∀j : Fin 11,(Field.raw false).testBit j.val=Nat.testBit 0x628 j.val := by
    decide +kernel
  exact fun j hj => (w j (by change j<14;omega)).trans (e ⟨j,hj⟩)

theorem Key.open (a : Key) (d : drop x n=a.load s) : Open x n := by
  have p : ∃u,a.word=false::u := by
    have g := a.footprint
    unfold Key.word at *
    cases e : recipe a.index with
    | nil => rw [e] at g;contradiction
    | cons b t =>
      cases b <;> exact ⟨_,rfl⟩
  obtain ⟨u,e⟩ := p
  rw [Key.load,e] at d
  exact opens (s:=prefixTape u (reserve 101 s)) d

theorem Key.tick (a : Key) (hn : 2≤n) (h : State x n i p) (d : drop x n=a.load s)
    (l : a.ok p i) :
    probe x n=decide (i=0) ∧
    State (steps x 1212) (n+1854) (a.update p i) (a.move p) ∧
    drop (steps x 1212) (n+1854)=s :=
  ⟨h.zero hn (a.open d),a.step hn h d l⟩

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

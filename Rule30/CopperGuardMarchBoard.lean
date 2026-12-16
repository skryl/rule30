import Rule30.CopperGuardMarchSync

/-!
Install the receiver below the common moving head. At the
chosen command the *entire rows* differ on just that head.
The lower initial preparation can differ between the two inputs.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry
open Pulse (Word)
open Ruler (frame)

def prepare (n : Nat) (w : Word) := Copper.plug (original n w) (ray n) (tick n)
def seed (n : Nat) (b : Bool) := prepare n (input n b)
def port (n : Nat) := Copper.port (ray n) (tick n)
def pin (n : Nat) := port n+31

variable (n : Nat) (b : Bool)

theorem position : ray n+↑(tick n)=pin n := by unfold pin port Copper.port;omega

theorem above (i : Int) (h : ray n≤i) :
    seed n b i=original n (input n b) i := Copper.upper _ _ _ _ _ h

theorem stable : Top (seed n b) 0 0x2ff := by
  intro i
  rw [above _ _ _ (by have := east n;omega),original,clock.fixed _
      _ (by change (0:Int)≤_;omega)]
  exact crown i

theorem mounted :
    Coupler.Panel (run (seed n b) (tick n)) (port n) ∧
    run (seed n b) (tick n) (pin n)=b := by
  obtain ⟨p,e⟩ := Copper.fit (original n (input n b)) (ray n) (tick n)
  exact ⟨p,e.trans (bit n b)⟩

theorem cross (i : Int) (h : i≠pin n) :
    run (seed n true) (tick n) i=run (seed n false) (tick n) i := by
  let j := i-↑(tick n)
  have f (v : Bool) : run (seed n v) (tick n) i=frame (seed n v) (tick n) j := by
    rw [frame,show j+↑(tick n)=i by unfold j;omega]
  rw [f,f]
  have := position n
  by_cases s : j<ray n
  · unfold seed prepare Copper.plug
    rw [Copper.lower _ _ _ _ _ s,Copper.lower _ _ _ _ _ s]
  have a : ray n<j := by unfold j at *;omega
  apply Ruler.same (a:=j) _ _ _ (Int.le_refl j)
  intro k l
  rw [above _ _ _ (by omega),above _ _ _ (by omega)]
  exact (edge n).2 _ (by omega)

def trial := Queue.Tower.trial (run (seed n b) (tick n)) (pin n) (!b)

theorem swap : trial n b=run (seed n (!b)) (tick n) := by
  funext i
  rw [trial,Queue.Tower.trial]
  split
  · rename_i a
    rw [a,(mounted ..).2]
  rename_i e
  cases b
  · exact (cross n i e).symm
  exact cross n i e

def west (n : Nat) := port n-41*↑(tick n)

theorem left : Canal.Lower (seed n b) (west n) 4 := Copper.rewound (mounted n b).1.1

def sender : Clock where
  x := seed n b
  d := 0
  P := 384
  E := Queue.Binary.age 0 (input n b)
  B j := Copper.locate (seed n b) 0 (west n) (384*2^j)
  H := (stable n b).returns (k:=0) (by decide +kernel)
  L j := Copper.found (left n b) (by have := east n;unfold west port Copper.port;omega) (dyad j)

theorem loaded : Queue.Binary.Loaded (sender n b) program := by
  have r : (List.ofFn fun i : Fin 10 => (0x2ff:Nat).testBit i.val)=Queue.Fast.raw program := by decide
  rw [Queue.Binary.Loaded,Queue.Binary.table,
    show (Queue.Fast.raw program).length=10 by decide]
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  exact stable n b i.val

theorem tap : (sender n b).tap (rank n)=ray n := by
  have h := clock.front (entry n (input n b)) (rank n)
  rw [clock.add] at h
  exact ((sender n b).change _).unique (GuardMeet.transfer h
    (fun i l => above n b i (Int.le_of_lt l)))

end Rule30.Copper.GuardMarch

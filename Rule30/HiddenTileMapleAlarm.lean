import Rule30.HiddenTileMapleChain
import Rule30.CompassQueueFlareHeartbeat
import Rule30.CompassQueueFlareKeyInstall

/-! The terminal is a Flare key. A single fixed cell keeps its
period eleven on every tick up to the first missing high, or
forever on rejection. No branch transcript enters the terminal. -/
namespace Rule30.HiddenTile.Maple
open Rotor.Front.Pair.Compass.Queue.Flare
open Difference.Pivot.Port (Card applyAll)
open Center (word_bit)
open Center.Reverse (word short)
open Column.Heartbeat (high)

def width (k : Nat) := 21+8647*k
def anchor (n k : Nat) := Key.tap n+8695*↑k
def start (k : Nat) := anchor (width k) k
def due (n t : Nat) := t+2+26*(n+2)
def date (k : Nat) := due (width k) (elapsed k)
def deck (n : Nat) := Key.destination Back.blank 0 n true
def room (n t : Nat) := 26*↑t+440≤3*Key.address n
def phase (n t : Nat) := (n+1+3*t)%11

variable {x y : Row} {s : Bool} {as cs : List Card} {n t k : Nat}

theorem enough (k : Nat) : room (width k) (elapsed k) := by
  unfold room width elapsed Key.address gate
  omega

theorem aligned (k : Nat) : phase (width k) (elapsed k)=0 := by
  unfold phase width elapsed
  omega

theorem finalDeck (g : Pine.Below x (Key.tap n) (deck n)) : Key.Open x n true := by
  constructor
  · intro i hi
    rw [g _ (by unfold Key.tap;omega),deck,Key.destination,if_pos hi]
    rfl
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<17
  · rw [word_bit _ _ h,g _ (by unfold Key.tap;omega),deck,Key.destination,
      if_neg (by omega),if_pos (by unfold Key.tap;omega),
      show (Key.address n+↑i-Key.address n).toNat=i by omega]
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  have u : Key.label (Key.index true)<2^17 := by decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u f)]

theorem State.key (g : State x (anchor n cs.length) s cs (deck n)) :
    Key.Open (run x (elapsed cs.length)) n true ∧
    run x (elapsed cs.length) (Key.tap n)=applyAll s cs := by
  have p := g.finish
  dsimp only at p
  rw [show atSite (anchor n cs.length) cs.length=Key.tap n by unfold atSite anchor;omega] at p
  exact ⟨finalDeck p.2,p.1⟩

theorem field (h : Key.Open (run x t) n true) (f : room n t)
    (i : Int) (hi : i<site (phase n t)+4) :
    x i=bit (47+(i-site (phase n t))) := by
  obtain ⟨a,j,p,e⟩ := Key.displacement h
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 from rfl] at e
  have w := Back.past (Key.base h)
  let r := i-143*(↑t+1)
  have z : r<Key.address n-32*↑t := by unfold r site phase at *;unfold room at f;omega
  have d : i<a := by unfold site phase at hi;unfold room at f;omega
  rw [p.1 i d,same (i:=Key.phase j+(i-a)) (j:=Key.phase j+(r-a)) (by unfold r;omega),
    ←p.1 r (by unfold r;omega),w _ z]
  exact same (by unfold r site phase Key.address gate;omega)

theorem armed (h : Key.Open (run x t) n true) (f : room n t) :
    Armed x (site (phase n t)) := by
  have u := field h f
  refine ⟨fun i hi => u i (by omega),?_⟩
  rw [word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word]
  generalize site (phase n t)=a
  rw [show a+1+1+1-a=3 by omega,show a+1+1-a=2 by omega,show a+1-a=1 by omega,Int.sub_self]
  decide

theorem begins (h : Key.Open (run x t) n true) (f : room n t) : Key.begins x := by
  refine ⟨47+(2-site (phase n t)),?_⟩
  intro i hi
  rw [field h f _ (by unfold site;omega)]
  exact same (by omega)

theorem State.armed (g : State x (start cs.length) s cs (deck (width cs.length))) :
    Armed x (site 0) := by
  have h := Maple.armed g.key.1 (enough _)
  rwa [aligned] at h

theorem State.accept (g : State x (start cs.length) s cs (deck (width cs.length))) :
    Prefix.alarm.eventually x ↔ applyAll s cs=true := by
  rw [Prefix.hears,Key.exact (begins g.key.1 (enough _)) g.key.1,g.key.2]

theorem State.clock (g : State x (start cs.length) s cs (deck (width cs.length))) :
    (∃ t,Column.Heartbeat.lost x t) ↔ applyAll s cs=true := by
  rw [Column.Heartbeat.event g.armed,←Prefix.hears,g.accept]

theorem State.pair (g : State x (start cs.length) s cs (deck (width cs.length))) :
    Column.detects x ↔ applyAll s cs=true := by
  rw [←Column.Heartbeat.local_test g.armed,g.clock]

def Trace (f : Nat → Row) (m d : Nat) (b : Bool) :=
  (∀ i,i<d ∨ b=false → f i 2=high m i) ∧
  (b=true → high m d=true ∧ f d 2=false)

theorem trace (h : Key.Open (run x t) n true) (f : room n t) :
    Trace (run x) (phase n t) (due n t) (run x t (Key.tap n)) := by
  have u := begins h f
  have a := armed h f
  cases e : run x t (Key.tap n)
  · have z := mt (Key.exact u h).mp (show run x t (Key.tap n)≠true by rw [e];decide)
    exact ⟨fun i _ => Column.Heartbeat.forever a z i,by simp⟩
  have v := Key.sent u h e
  rw [show t+3+26*(n+2)=due n t+1 by unfold due;omega] at v
  have r := Column.Heartbeat.clock a v
  exact ⟨fun i l => r.2.1 i (l.resolve_right (by decide)),fun _ => r.2.2⟩

theorem State.trace (g : State x (start cs.length) s cs (deck (width cs.length))) :
    Trace (run x) 0 (date cs.length) (applyAll s cs) := by
  have z := Maple.trace g.key.1 (enough _)
  rwa [aligned,g.key.2] at z

theorem State.sent (g : State x (start cs.length) s cs (deck (width cs.length)))
    (p : applyAll s cs=true) :
    first x (date cs.length+1) ∧ Column.Heartbeat.breaks x (date cs.length) := by
  have z := Key.sent (begins g.key.1 (enough _)) g.key.1 (g.key.2.trans p)
  rw [show elapsed cs.length+3+26*(width cs.length+2)=date cs.length+1 by
      unfold date due;omega] at z
  exact ⟨z,Column.Heartbeat.missing g.armed z⟩

end Rule30.HiddenTile.Maple

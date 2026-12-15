import Rule30.CompassQueueFlareFocusMove

/-! One pass on any cyclic table. The chosen prefix u and remaining
length determine the opening. All words of that length use the same
origin, location, polarity, time and stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Pulse (Word)
open CTS (Program Config initial next)
open Plan (Target)
open Fast (Clock)

variable (q : Clock) (p : Program) (u w : Word)

def test := facing q (launch 0 (u++w)) (duration p u w.length) (address u)
def tick (l : Nat) := q.P*duration p u l
def pin (l : Nat) := Key.tap (station (tick q p u l))

theorem opens : Key.Open (run (test q p u w) (tick q p u w.length))
    (station (tick q p u w.length)) (sense q (address u)) := by
  rw [←polarity q (launch 0 (u++w))]
  exact opening ..

theorem prior (t : Nat) (l : t<tick q p u w.length) :
    ¬Prefix.alarm.fires (run (test q p u w) t) ∧ ¬Key.event (run (test q p u w) t) := by
  have e := Key.clear (Key.starting (base (age q (launch 0 (u++w)))
    (duration p u w.length) (address u))) (opens q p u w) (Nat.le_of_lt l)
  rw [Prefix.fires]
  exact ⟨e.1,fun b => Nat.ne_of_lt l (e.2.mp b)⟩

theorem uniqueTest (t : Nat) : Key.event (run (test q p u w) t) ↔ t=tick q p u w.length :=
  unique ..

theorem verdict :
    rings (test q p u w) ↔ (w++batch p 0 u).head?=some true :=
  detects (c:=age q (launch 0 (u++w))) (stamp p u w)

theorem physical :
    run (test q p u w) (tick q p u w.length) (pin q p u w.length)=sense q (address u) ↔
    (w++batch p 0 u).head?=some true := by
  rw [←verdict q p u w]
  exact (Key.exact (Key.starting (base (age q (launch 0 (u++w)))
    (duration p u w.length) (address u))) (opens q p u w)).symm

theorem arrive (a : (w++batch p 0 u).head?=some true) :
    first (test q p u w) (315+209*tick q p u w.length) :=
  firstAlarm (c:=age q (launch 0 (u++w))) (stamp p u w) a

theorem offset :
    launch 0 (u++true::w)=launch 0 (u++false::w)+2^(address u+1) := by
  rw [added,added,body,body,Nat.pow_succ,limit,Nat.zero_add]
  simp [address,Bool.toNat,Nat.mul_add]
  omega

theorem single :
    let t := tick q p u (w.length+1)
    let a := pin q p u (w.length+1)
    Copy.flip (run (test q p u (false::w)) t) a=run (test q p u (true::w)) t := by
  dsimp only [test]
  rw [offset]
  exact exchange q (launch 0 (u++false::w)) (duration p u (w.length+1)) (address u)

theorem source {d : Target} (g : Queue.phase d.prog (address u)=d.mark) :
    rings (test q d.prog u w) ↔
      d.marked (iterateSource next (initial d.prog (u++w)) u.length) := by
  rw [verdict,complete]
  exact ⟨fun a => ⟨g,a⟩,fun a => a.2⟩

variable {q : Clock} {k : Nat} (h : q.P=2^k)

def reader :=
  clock (age q (launch 0 (u++w))) (duration p u w.length) (address u) k h

theorem configured (g : q.Loaded p) :
    (reader p u w h).Loaded p :=
  loaded (c:=age q _) h _ _ (agedLoaded q _ g)

theorem follows (g : q.Loaded p) (i : Nat) (l : i<u.length) :
    let c := reader p u w h
    let s := iterateSource next (initial p (u++w)) i
    ∃ n<duration p u w.length,c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      (¬Prefix.alarm.fires (run (test q p u w) (q.P*n)) ∧
        ¬Key.event (run (test q p u w) (q.P*n))) ∧
      ∃ t,0<t ∧ n+t≤duration p u w.length ∧
        (∀ d,c.RawMove (Fast.shape p) (c.row n) d ↔ d=t) ∧ c.State (next s) (n+t) := by
  obtain ⟨n,a,y,b,z⟩ := allPrior (configured p u w h g)
    (u:=u) (w:=w) rfl i l
  exact ⟨n,a,y,b,prior q p u w _ (Nat.mul_lt_mul_of_pos_left a q.positive),z⟩

theorem atHead {d : Target} (g : Queue.phase d.prog (address u)=d.mark) :
    let c := reader d.prog u w h
    let s := iterateSource next (initial d.prog (u++w)) u.length
    let n := duration d.prog u w.length
    c.State s n ∧ c.parse (c.row n) (address u) s.tape=true ∧
    c.tap (address u+1)+↑(q.P*n:Nat)=pin q d.prog u w.length ∧
    (rings (test q d.prog u w) ↔ c.Mark d.prog.size d.mark.val (c.row n)) := by
  let c := reader d.prog u w h
  let n := duration d.prog u w.length
  have a := state (c:=c) d.prog (u:=u) (w:=w) rfl
  have e : c.E+n=launch (address u) (w++batch d.prog 0 u) := stamp ..
  dsimp only
  refine ⟨a,?_,?_,(source q u w g).trans (c.mark (p:=d) a)⟩
  · rw [complete]
    exact (c.parsed e ..).mpr ⟨rfl,rfl⟩
  unfold reader
  rw [selected]
  change pin q d.prog u w.length-↑(q.P*n:Nat)+↑(q.P*n:Nat)=_
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus

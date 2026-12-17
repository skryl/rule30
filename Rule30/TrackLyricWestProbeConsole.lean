import Rule30.TrackLyricWestProbeAlphabet

/-! One continuous boundary control. Waiting, listening and flushing
all update the same live bank. The only variable-size state at the
port consists of the remaining countdown, elapsed time and the
latest occupied echo time. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

inductive Mode where
  | idle (remaining : Nat) (bank : Bank)
  | listen (remaining elapsed occupied : Nat) (bank : Bank)
  | off

def prepare (q : Nat) (b : Bank) : Mode :=
  if armed q then .listen q 0 0 (reset b) else .idle q b
def packet (q : Nat) (z : Pair) : Packet :=
  if q=0 then none else some ⟨z,decide (q=1)⟩
def poll (p : CTS.Program) (q a h : Nat) (b : Bank) : Mode :=
  let c := (b 0).now
  if c.echo .done then
    if lit c then .off else prepare (wait p (h/2)-a) b
  else .listen q a h b
def advance (p : CTS.Program) (z : Pair) : Mode → Mode
  | .off => .off
  | .idle q b => prepare (q-1) (pulse none b)
  | .listen q a h b =>
    let y := pulse (packet q z) b
    let c := (y 0).now
    let u := if tag c.msg then 0 else a+1
    poll p (q-1) u (if c.echo .occupied then u else h) y

def process (p : CTS.Program) (f : Nat → Pair) (b : Bank) (N : Nat) : Nat → Mode
  | 0 => prepare (startDelay p N) b
  | t+1 => if t<beginTime p N then process p f b N t
    else advance p (f (t+1)) (process p f b N t)
def ring (p : CTS.Program) (f : Nat → Pair) (b : Bank) (N t : Nat) :=
  0<t ∧ process p f b N (t-1)≠.off ∧ process p f b N t=.off
def enter (p : CTS.Program) (f : Nat → Pair) (b : Bank) (N T D : Nat) :=
  beginTime p N≤T-D ∧ D≤T ∧
    ∃v,process p f b N (T-D)=.listen D 0 0 (reset v)

variable {p : CTS.Program} {f : Nat → Pair} {b v : Bank} {N t u s q d h : Nat}

theorem beforeStart (f : Nat → Pair) (b : Bank) (l : t≤beginTime p N) :
    process p f b N t=prepare (startDelay p N) b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [process,if_pos (by omega),ih (by omega)]

theorem advanceAt (f : Nat → Pair) (b : Bank) (l : beginTime p N≤t) :
    process p f b N (t+1)=advance p (f (t+1)) (process p f b N t) := by
  rw [process,if_neg (by omega)]

theorem later (a : process p f b N s=.off) (l : s≤t) :
    process p f b N t=.off := by
  induction l with
  | refl => exact a
  | step _ ih => rw [process,ih];split <;> rfl

theorem once (a : ring p f b N t) (e : ring p f b N u) : t=u := by
  rcases a with ⟨_,m,h⟩
  rcases e with ⟨_,n,g⟩
  by_cases r : t<u
  · exact False.elim (n (later h (by omega)))
  by_cases k : u<t
  · exact False.elim (m (later g (by omega)))
  omega

theorem drifting (a : process p f b N s=prepare (3*2^h+d) v)
    (l : beginTime p N≤s) (m : d<3*2^h) :
    ∃y,process p f b N (s+d)=.listen (3*2^h) 0 0 (reset y) := by
  induction d generalizing s v with
  | zero => exact ⟨v,by rw [Nat.add_zero,a,Nat.add_zero,prepare,if_pos (trigger h)]⟩
  | succ d ih =>
    have g : ¬armed (3*2^h+(d+1)) := silence (j:=h) ⟨by omega,by omega⟩
    have e : process p f b N (s+1)=prepare (3*2^h+d) (pulse none v) := by
      rw [advanceAt f b l,a,prepare,if_neg g,advance,show 3*2^h+(d+1)-1=3*2^h+d by omega]
    rw [show s+(d+1)=s+1+d by omega]
    exact ih e (by omega) (by omega)

theorem launchAt (a : process p f b N s=prepare q v)
    (l : beginTime p N≤s) (m : fit q h) :
    enter p f b N (s+q) (3*2^h) := by
  obtain ⟨x,y⟩ := m
  refine ⟨by omega,by omega,?_⟩
  let d := q-3*2^h
  have e : process p f b N s=prepare (3*2^h+d) v := by
    rw [a,show 3*2^h+d=q by unfold d;omega]
  rw [show s+q-3*2^h=s+d by unfold d;omega]
  exact drifting e l (by unfold d;omega)

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid

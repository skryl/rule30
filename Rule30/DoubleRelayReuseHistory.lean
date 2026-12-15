import Rule30.DoubleRelayReuseLink

/-!
For odd opening words and an enabled first command, the second
write can itself be used. The command and both intervening eastern
signals may vary independently throughout the proof. The pair of
rays bordering the next operation has the same history through
tick 41 for all those possibilities.
-/
namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler Routing.Op

def odd (b : Bool) : Digit := if b then 3 else 1
def stored (b : Bool) := debit (odd b) true

/-- Two low bits per tick, tick thirteen at the least significant end. -/
def edge (b : Bool) (t : Nat) : Nat :=
  ((if b then 0x26363636335b03 else 0x1b3363b35b00ce) >>> (2*t)) &&& 3

def past (b : Bool) : Nat → Row → Row
  | 0,y => y
  | n+1,y => past b n (rewind (edge b n) y)

def shieldAgain (y : Row) := rewind 1 (rewind 1 y)
def install (b : Bool) (y : Row) := link (odd b) true (past b 27 (shieldAgain y))

theorem pastPins {x y : Row} {k : Nat} (b : Bool) (n : Nat) (a : Pins x k y) :
    Pins (past b n x) k (past b n y) := by
  induction n generalizing x y with
  | zero => exact a
  | succ n ih => exact ih (rewindPins _ a)

theorem installPins {x y : Row} {k : Nat} (b : Bool) (a : Pins x k y) :
    Pins (install b x) (68+k) (install b y) :=
  linkPins _ _ (pastPins _ _ (rewindPins _ (rewindPins _ a)))

theorem through {b : Bool} {x y : Row} (n : Nat) (h : LeftEq x (past b n y))
    (e : ∀ t<n, Packet.Has (frame x t) 0 2 (edge b t)) :
    LeftEq (frame x n) y := by
  induction n generalizing y with
  | zero => rw [Ruler.origin];exact h
  | succ n ih =>
    rw [Ruler.add]
    exact rewound (ih h (fun t l => e _ (by omega))) (e _ (by omega))

def enterBand (b c e p : Bool) :=
  patch (second (odd b) true c (stored b) e) 46 p

def look (a : Band) (t : Nat) := (many a (t/3)).after (t%3)

def before (b : Bool) (x : Row) (e p : Bool) :=
  stage x (stored b) e p

def outcome (b : Bool) (x : Row) (e p : Bool) := frame (before b x e p) 27

private theorem traceBand {x : Row} {a : Band} (h : a.Has x 0) (t : Nat) :
    (look a t).Has (frame x t) 0 := by
  have k := (triples h (t/3)).run (t%3)
  rw [←Ruler.add,show 3*(t/3)+t%3=t by omega] at k
  exact k

set_option maxHeartbeats 6000000 in
private theorem borderTest (b c e p : Bool) (t : Fin 27) :
    let v := look (enterBand b c e p) t.val
    2≤v.width ∧ Packet.agree 2 v.word (edge b t.val)=true := by
  decide +revert +kernel

private theorem guardTest (b c e p : Bool) :
    let v := many (enterBand b c e p) 9
    v.Shows 0 true ∧ v.Shows 1 false ∧ v.Shows 2 false ∧
    v.Shows 3 false ∧ v.Shows 4 (sign (stored b) p) ∧ v.Shows 5 true := by
  decide +revert +kernel

def Fringe (w : Row) (s : Bool) :=
  w 0=true ∧ w 1=false ∧ w 2=false ∧ w 3=false ∧ w 4=s ∧ w 5=true

variable {x y : Row} {b : Bool}

private theorem into (a : Loaded (view x) (odd b) true (x 0)) (e p : Bool) :
    (enterBand b (x 0) e p).Has (before b x e p) 0 := by
  have h : (first (odd b) true (x 0)).Has (frame (view x) 11) 0 := by
    rw [show 11=2+3*3 from rfl,Ruler.add]
    exact triples (a.run 2) 3
  have r := (patched (patched (patched h 4 (hi (stored b))) 9 (lo (stored b))) 50 e).run 2
  exact patched r 46 p

private theorem showFringe {a : Band} {s : Bool} (h : a.Has x 0)
    (g : a.Shows 0 true ∧ a.Shows 1 false ∧ a.Shows 2 false ∧
      a.Shows 3 false ∧ a.Shows 4 s ∧ a.Shows 5 true) : Fringe x s := by
  obtain ⟨m,n,o,r,u,t⟩ := g
  exact ⟨h.showBit m,h.showBit n,h.showBit o,h.showBit r,h.showBit u,h.showBit t⟩

set_option maxHeartbeats 2000000 in
theorem history (a : Loaded (view x) (odd b) true (x 0)) (e p : Bool) :
    (∀ t<27, Packet.Has (frame (before b x e p) t) 0 2 (edge b t)) ∧
    Fringe (outcome b x e p) (sign (stored b) p) := by
  have h := into a e p
  constructor
  · intro t ht
    obtain ⟨l,k⟩ := borderTest b (x 0) e p ⟨t,ht⟩
    have u := traceBand h t
    have r : Packet.Has (frame (before b x e p) t) 0
        (look (enterBand b (x 0) e p) t).width (look (enterBand b (x 0) e p) t).word :=
      fun i hi => (u i hi).symm
    exact r.replace l k
  exact showFringe (triples h 9) (guardTest b (x 0) e p)

theorem late (h : LeftEq x (install b y)) (g : x 1=true) (e p : Bool) :
    let w := outcome b x e p
    LeftEq w (shieldAgain y) ∧ digit w=minus (stored b) p ∧ Fringe w (sign (stored b) p) := by
  unfold install at h
  have u := fork h g (stored b) e p
  obtain ⟨k,v⟩ := history (b:=b) (linked h g) e p
  exact ⟨through 27 u.1 k,u.2.2.2,v⟩

end Rule30.Two.Feedback.Five.OutPort.Reuse

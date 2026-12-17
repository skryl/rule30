import Rule30.TrackLyricWestProbeTapsWave

/-! The two address sweeps in physical ticks. The scanner is
driven only by the anchor and surviving slow pulse. Data move
through one neighboring cell per tick. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

def front (p : CTS.Program) :=
  push (fun _ => begin p) (fun t x q =>
    if (array t x).tap then (issue q (array t x).digit).1 else q)
def copy (p : CTS.Program) (g : Signal) (t x : Nat) :=
  lock (fun u => east g u x) (fun u => (issue (front p u x) (array u x).digit).2) t
def search (p : CTS.Program) (a g : Signal) :=
  pull (stop a) (fun _ _ => (returning p,blank)) (fun t x q =>
    if (array t x).tap then turn (copy p g t x) q.1 else q)
def paint (p : CTS.Program) (a g : Signal) (t x : Nat) :=
  lock (fun u => west a g u x) (fun u => (search p a g u x).2) t

variable {a g : Signal} {p : CTS.Program} {s m t i : Nat}

theorem forwardAt (p : CTS.Program) (l : 2^m≤s) (u : i≤m) :
    front p (s+site i) (site i)=wind p s i := by
  unfold front
  apply out _ _ (wind p s) _ _ _ u
  · rfl
  · intro j e
    have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt e)) l
    have c : (array (s+site j) (site j)).tap=true := by rw [exposed h];rfl
    rw [if_pos c]
    rfl
  intro j x _ z y q
  rw [transparent z y (Nat.le_add_left ..),if_neg (by decide)]

theorem captured (p : CTS.Program) (h : final g s) (l : 2^m≤s)
    (u : i≤m) (v : s+site i≤t) :
    copy p g t (site i)=token p s i := by
  rw [copy,hold (forwardPulse h _) _ v,forwardAt p l u]
  rfl

def result (p : CTS.Program) (s m i : Nat) :=
  (back p s i (m-i),marksAt p s m i)

theorem scanBack (p : CTS.Program) (e : final a (2^(m+1))) (h : final g s)
    (l : 2^(m+1)≤s) (u : i≤m) :
    search p a g (s+2*site m-site i) (site i)=result p s m i := by
  have r := Nat.two_pow_pos m
  have z : 2^m≤s := by rw [Nat.pow_succ] at l;omega
  unfold search
  apply inward _ _ _ (result p s m) (by omega) _ _ _ _ u
  · intro x y;exact endGate e (by omega)
  · rw [result,Nat.sub_self,marksAt,if_pos rfl,back]
  · intro j y
    have v := mono (Nat.le_of_lt y)
    have q := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt y)
    rw [present (by omega),if_pos rfl,captured p h z (Nat.le_of_lt y) (by omega)]
    rw [result,result]
    dsimp only
    rw [marksAt,if_neg (by omega)]
    have b : back p s j (m-j)=
        (turn (token p s j) (back p s (j+1) (m-(j+1)))).1 := by
      rw [show m-j=m-(j+1)+1 by omega,back]
    rw [b,signs]
  intro j x y z w q
  have k := mono (show j+1≤m by omega)
  rw [transparent z w (by omega),if_neg (by decide)]

theorem painted (p : CTS.Program) (e : final a (2^(m+1))) (h : final g s)
    (l : 2^(m+1)≤s) (u : i≤m) (b : s+2*site m-site i≤t) :
    paint p a g t (site i)=marksAt p s m i := by
  rw [paint,hold (reflected e h l (mono u)) _ b,scanBack p e h l u]
  rfl

theorem learned (e : final a (2^(m+1))) (h : final g s)
    (l : 2^(m+1)≤s) (y : Visit p s m) :
    (search p a g (s+2*site m) 0).1.card=some y.card := by
  have k := scanBack p e h l (Nat.zero_le _)
  rw [site,Nat.sub_zero] at k
  rw [k]
  exact request y

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple

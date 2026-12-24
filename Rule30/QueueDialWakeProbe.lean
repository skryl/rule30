import Rule30.QueueDialWakeTravel

/-! One continuous path reads every head. The first pulse count is
made at the old mark, the others at the new mark using the train
which has kept travelling from the old one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def atPair (m z s k d : Nat) :=
  train (wire p w m z) (clock s z) k d

def quiet (s m : Nat) (old : Option Bool) (r : Nat) :=
  ¬∃d,d<r ∧ atPair p w m (m/2) s (factor old*2) d

theorem silence (s m : Nat) (old : Option Bool) (r : Nat) :
    quiet p w s m old r ↔ timeout p w s m old r := by
  simp only [quiet,atPair,heard p w _ _ _ _ _ (Nat.le_refl _),timeout,window]

def service (s m : Nat) (old : Option Bool) (r : Nat) (c : Bool) (j d : Nat) :=
  ∃u v t,(u<r ∧ atPair p w m (m/2) s (factor old*2) u) ∧
    encounter p w (s+u) (m/2) j ∧
    atPair p w m (j/2) (s+u) (factor old*2) v ∧
    c=(!localBit p w (s+u+v) j) ∧
    atPair p w m (j/2) (s+u+v) (factor old*(if c then 0 else 1)) t ∧ d=u+v+t

theorem served (s m : Nat) (old : Option Bool) (r : Nat) (c : Bool) (j d : Nat) :
    service p w s m old r c j d ↔ pop p w s m old r c j d := by
  by_cases k : m/2≤j/2
  · simp only [service,pop,window,atPair,heard p w _ _ _ _ _ (Nat.le_refl _),
      heard p w _ _ _ _ _ k]
  constructor <;> rintro ⟨_,_,_,_,e,_⟩ <;> have := e.1 <;> omega

def segment (n : Nat) :=
  let z := mark p w n/2
  track z (point p w n/2) (clock (Gauge.age p w n+Gauge.front p w n*4) z)

def setup := track 0 (mark p w 0/2) (clock (Gauge.scale p w) 0)

def date (n : Nat) := clock (Gauge.age p w n) (mark p w n/2)

theorem beginning (n : Nat) :
    segment p w n (date p w n)=siteAt (date p w n) (mark p w n/2) := by
  have := older p w n
  exact approach _ _ _ _ (by omega) (by unfold date clock;omega)

theorem loaded :
    setup p w (date p w 0)=segment p w 0 (date p w 0) := by
  rw [beginning]
  apply depart
  have h : Gauge.scale p w≤Gauge.age p w 0 := by
    change Gauge.scale p w≤Gauge.scale p w*(body (flow p w 0)+2)
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold date clock;omega

theorem joined (n : Nat) :
    segment p w n (date p w (n+1))=segment p w (n+1) (date p w (n+1)) := by
  rw [beginning,saved]
  apply depart
  have := Chase.gap p w n
  unfold date clock;rw [saved];omega

theorem moves (n t : Nat) :
    segment p w n (t+1)=segment p w n t+1 ∨ segment p w n (t+1)=segment p w n t-1 :=
  speed ..

theorem scanSites (n m : Nat) (l : 2*(mark p w n/2)≤m) (u : m≤point p w n) :
    let s := Gauge.age p w n+Gauge.front p w n*4
    let t := clock s (m/2)
    localBit p w s m=(run ((Bearing.code p).row w) t
      (segment p w n t-↑(m%2:Nat)) != Skate.phase (m/2) (m%2)) :=
  crossing p w _ (mark p w n/2) (point p w n/2) m (by omega) (by omega)

theorem echoSite (n : Nat) :
    let m := point p w n
    let s := Gauge.age p w n+Gauge.front p w n*8
    let t := clock s (m/2)
    t≤date p w (n+1) ∧ localBit p w s m=(run ((Bearing.code p).row w) t
      (segment p w n t-↑(m%2:Nat)) != Skate.phase (m/2) (m%2)) := by
  have := Chase.gap p w n
  exact ⟨by unfold date clock;rw [saved];omega,
    response p w (Gauge.age p w n+Gauge.front p w n*4) (mark p w n/2) _ _ (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake

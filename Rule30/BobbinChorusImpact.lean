import Rule30.BobbinChorusCells

/-! The first altered ray changes the scheduled physical head and the eventual alarm. All earlier scheduled head cells agree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def arrival (i k : Nat) := mark (delay i) (depth i k)
def label (n j t : Nat) := point n t ((carrier n).tap (j+1))
def trial (i k s : Nat) := Echo.trial (delay i) (depth i k) s

theorem identifies (h : pending i k) (t : Nat) :
    wire i k t=label (delay i) (i+k) t := by
  have a := h.1
  rw [label,(reach (r:=i+k+1) (by omega)).2,wire,Echo.site,depth,rank,
    show i+1+k=i+k+1 by omega]

theorem erased (g : pending i k)
    (h : Rightmost x (actual (delay i) (tick (i+k))) (wire i k (tick (i+k)))) :
    ∀ j w,¬Crossing.parse (delay i) true true (i+k) x j (true::w) := by
  obtain ⟨v,q⟩ := heard g
  have e := Pin.date _ _ (Pin.forever (i+k))
  unfold Pin.tape at q
  rw [q] at e
  intro j w
  unfold Crossing.parse
  apply Queue.Binary.noHead (c:=carrier (delay i)) (n:=Pin.elapsed true true (i+k))
    (j:=i+k) (v:=v) (head:=true) e
  rw [identifies g] at h
  rw [Echo.carrier,←Crossing.seen,Crossing.moving,Crossing.now]
  exact ⟨h.1,fun _ f => h.2 _ (by unfold label point Echo.tick Echo.carrier;omega)⟩

theorem ahead (g : pending i k) (l : j<i+k)
    (h : Rightmost x (actual (delay i) t) (wire i k t)) :
    x (label (delay i) j t)=actual (delay i) t (label (delay i) j t) := by
  have := (carrier (delay i)).decreasing (show j+1<i+k+1 by omega)
  apply h.2
  rw [identifies g]
  unfold label point
  omega

structure Effective (c : Fin 13) (i k s : Nat) : Prop where
  before : ∀ j,j<i+k →
    trial i k s (tick j) (label (delay i) j (tick j))=
      actual (delay i) (tick j) (label (delay i) j (tick j))
  changes : trial i k s (tick (i+k)) (wire i k (tick (i+k)))≠raw i k (tick (i+k))
  denies : ∀ j w,¬Crossing.parse (delay i) true true (i+k) (trial i k s (tick (i+k))) j (true::w)
  signal : reports c (trial i k s) (arrival i k)

theorem impact {c : Fin 13} {q : Fin 256} (g : active c q i k) (l : s≤tick (i+k)) :
    Effective c i k s := by
  have e := Echo.ray (delay i) (depth i k) l
  refine ⟨?_,e.1,erased g.1 e,?_⟩
  · intro j h
    by_cases u : tick j<s
    · rw [trial,Echo.trial,QueueVeto.Frontier.Trace.edit,if_pos u]
      rfl
    exact ahead g.1 h (Echo.ray _ _ (Nat.le_of_not_gt u))
  obtain ⟨a,_,_,b,v⟩ := during g.1
  rw [←g.2.1]
  exact first _ a (by omega)

theorem causal {c : Fin 13} {q : Fin 256} (g : active c q i k)
    (h : Rightmost x (actual (delay i) s) (wire i k s)) (l : s≤tick (i+k)) :
    let y := run x (tick (i+k)-s)
    y (wire i k (tick (i+k)))≠raw i k (tick (i+k)) ∧
    (∀ j w,¬Crossing.parse (delay i) true true (i+k) y j (true::w)) ∧
    reports c (run x) (arrival i k-s) := by
  have v := follows h (tick (i+k)-s)
  rw [Nat.add_sub_of_le l] at v
  obtain ⟨a,_,_,b,u⟩ := during g.1
  refine ⟨v.1,erased g.1 v,?_⟩
  rw [←g.2.1]
  exact fromRay h a (by omega)

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus

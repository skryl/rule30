import Rule30.DoubleRelayBobbinTrackOriginRank

/-! Two distinct matching snapshots, even spurious ones, leave more than seven times the elapsed duration for a fresh checksum on the fixed two-column station. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

variable {p : CTS.Program} {w v : Word} {s t n m : Nat}

/-- The stipulated physical snapshot does not authenticate any
previous command. The rank and the elapsed time are proof parameters,
not arguments of the estimator. -/
def Appears (p : CTS.Program) (w v : Word) (n t : Nat) :=
  ∀i : Int,run (ready p w) t (i+↑t+2*↑(Queue.stamp p w))=Queue.install p (3*n) v i

def age (p : CTS.Program) (v : Word) (n : Nat) :=
  (Queue.panel p).P * (8^n * (Queue.body v+1))+1

theorem appears_iff :
    Appears p w v n t ↔ Ruler.frame ((Queue.code p).row w) t=Queue.install p (3*n) v := by
  simp only [Appears,raw]
  exact ⟨fun e => funext e,fun e i => congrFun e i⟩

theorem opening (o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) n t) :
    Appears p w (iterateSource CTS.next (CTS.initial p w) n).tape n t :=
  appears_iff.mpr o.arrival

private theorem origin_time (p : CTS.Program) (t : Nat) :
    Edge (Ruler.frame (core p) t) (-2*↑t) := by
  have z := (left p).after t
  constructor
  · rw [Ruler.frame,show -2*↑t+(↑t:Int)=0-↑t by omega]
    exact z.1
  intro i h
  exact z.2 _ (by omega)

theorem date_iff :
    Appears p w v n t ↔ Queue.stamp p w+t=age p v n := by
  have a : Queue.install p (3*n) v=Ruler.frame (core p) (age p v n) := by
    rw [Queue.install,Queue.Panel.deck,(Queue.panel p).fromSeed,Queue.formula,
      Nat.pow_mul,show (2:Nat)^3=8 by decide]
    rfl
  rw [appears_iff,Queue.encoded,Queue.prepared,←Ruler.add,a]
  constructor
  · intro h
    have d := origin_time p (Queue.stamp p w+t)
    change Ruler.frame (core p) _=_ at h
    rw [h] at d
    have z := unique d (origin_time p (age p v n))
    omega
  intro h
  rw [h]
  rfl

theorem Appears.strobes (a : Appears p w v n t) :
    Balance w v n (t/(Queue.panel p).P) := by
  have d := date_iff.mp a
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,age] at d
  have u : 0<(Queue.panel p).P := (Queue.panel p).e.positive _
  have e : t+(Queue.panel p).P*(Queue.body w+1)=
      (Queue.panel p).P*(8^n*(Queue.body v+1)) := by omega
  rw [Balance,←Nat.add_mul_div_left _ _ u,e,Nat.mul_div_cancel_left _ u]

theorem stage_growth (p : CTS.Program) (v : Word) {n m : Nat} (l : n<m) :
    8*(age p v n-1)≤age p v m-1 := by
  rw [age,age,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_left_comm,
    ←Nat.mul_assoc 8,←Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

theorem period_room (p : CTS.Program) (w : Word) : 1<Queue.stamp p w :=
  Nat.succ_lt_succ (Nat.mul_pos ((Queue.panel p).e.positive _) (Queue.range ..).1)

theorem room (a : Appears p w v n s) (b : Appears p w v m t) (l : s<t) :
    n<m ∧ 7*s<t-s := by
  have g := date_iff.mp a
  have h := date_iff.mp b
  have z := period_room p w
  rcases Nat.lt_trichotomy n m with e|e|e
  · have r := stage_growth p v e
    exact ⟨e,by omega⟩
  · subst m;omega
  have r := stage_growth p v e
  omega

end Rule30.DoubleRelay.Bobbin.Track.Origin

import Rule30.QueueDialFoldBridge

/-! Separate diagnostics on the real generated head and the
incoming westbound signal. Only the latter carries the general
all-time reversal guarantee. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto

variable (p : Frontier.Route) (q : Request)
def head := point p q (activation q) ((clock p q).tap (k q+1))
def changed (i : Int) :=
  Copper.flip (run (start p q) (activation q)) (head p q) (point p q (activation q) i)
def port := Frontier.origin q.w.length
def aim (s : Nat) := port q+↑(contact p q-s)
def trial (s t : Nat) := if t<s then run (start p q) t else
  run (Copper.flip (run (start p q) s) (aim p q s)) (t-s)
def reverses (s : Nat) :=
  (result q=false → ∀ t, ¬Watched.alarm.fires (trial p q s t)) ∧
  (result q=true →
    Watched.alarm.fires (trial p q s (report p q)) ∧
      ∀ t<report p q, ¬Watched.alarm.fires (trial p q s t))

theorem oldHead (m j : Nat) (u : Word) :
    ¬Binary.parse (clock p q) m (changed p q) j (result q::u)=true := by
  have e : (clock p q).E+activation q=Binary.age (k q)
      (result q::(if result q then [false] else [])) := by
    have r := elapsedAge q (k q) (fun i h => before q _ (by omega))
    rw [compared] at r
    change entry q+strobe q (k q)=Binary.age (k q) (Parity.result (result q)) at r
    change entry q+strobe q (k q)=_
    rw [r]
    cases result q <;> rfl
  apply Binary.noHead e
  rw [clock,slideAt,dated,preserve]
  have h : changed p q=Frontier.view p q.w q.b := by
    funext i
    rw [changed,head,alignedTap,point,start,←run_add,dated]
    rfl
  rw [h]
  exact Frontier.switched _ _ _

theorem direct :
    let p := Frontier.direct
    let r := port q-↑(contact p q)
    r+↑(activation q)=head p q ∧
    CopperGuard.altered (start p q) (activation q) r (contact p q) (port q)= !result q := by
  dsimp only
  constructor
  · rw [head,alignedTap,point,dated]
    have h := Frontier.align Frontier.direct q.w q.b
    change Frontier.point _ _ _ _ (Frontier.pin q.w q.b)=_ at h
    have := contactDate Frontier.direct q
    have := dated q
    unfold Frontier.point at *
    unfold port
    omega
  have h := CopperGuard.along (start Frontier.direct q) (activation q)
    (port q-↑(contact Frontier.direct q)) _ (Nat.le_of_lt (later Frontier.direct q).1)
  rw [Int.sub_add_cancel] at h
  exact (Bool.eq_not_of_ne h.1).trans (congrArg Bool.not (delivery Frontier.direct q))

theorem translated (s : Nat) :
    aim p q s=Frontier.aim p q.w q.b (delta q+s) := by
  have := contactDate p q
  unfold aim port Frontier.aim
  omega

theorem diagnostic (s t : Nat) :
    trial p q s t=Frontier.trial p q.w q.b (delta q+s) (delta q+t) := by
  simp only [trial,Frontier.trial,start,translated,←run_add,
    Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem transfer (s : Nat) (g : Frontier.Reversed p q.w q.b (delta q+s)) :
    reverses p q s := by
  constructor
  · intro h t
    rw [diagnostic]
    exact g.1 h _
  intro h
  constructor
  · rw [diagnostic,reportDate]
    exact (g.2 h).1
  intro t l
  rw [diagnostic]
  exact (g.2 h).2 _ (by rw [←reportDate p q];omega)

theorem veto : reverses p q (contact p q) := by
  apply transfer
  rw [contactDate]
  exact Frontier.veto _ _ _

theorem path (g : delta q+release q=Frontier.base q.w q.b)
    (u : Nat) (h : u≤Frontier.flight q.w.length) :
    let s := release q+u
    let p := Frontier.fixed
    run (start p q) s (aim p q s)=result q ∧ reverses p q s := by
  dsimp only
  constructor
  · rw [start,←run_add,translated,←Nat.add_assoc,g]
    exact Frontier.literal q.w q.b u h
  apply transfer
  rw [←Nat.add_assoc,g]
  exact Frontier.reverses q.w q.b u h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold

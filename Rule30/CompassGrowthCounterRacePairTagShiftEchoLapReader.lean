import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapLookup

/-!
Reader with a moving cursor. The nine-clock-bit window ends
eight ticks after its nominal date. The cursor samples used
in the same report arrived within that window. Only one
parity bit persists in addition to the geometric control.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
open Cursor

def oddPulse (r : Nat → Row) : Nat → Bool
  | 0 => false
  | t+1 =>
    match Payload.Cut.tap r t with
    | .firstRead _ => !oddPulse r t
    | _ => oddPulse r t

def report (r : Nat → Row) (s : Cursor.State) (t : Nat) :=
  match Payload.Cut.tap r t with
  | .firstRead a => if oddPulse r t then none else some (readAt r (walk s t) t (!a))
  | _ => none

def timely (r : Nat → Row) (c : Nat) (b : Bool) (t : Nat) :=
  ∀u≤t,Payload.Cut.tap r u=Payload.pulse u (turn c b u)

variable {n m c j d k t i g : Nat} {b : Bool} {v : Stream} {r : Nat → Row}

theorem parity (h : timely r c b (11*g)) : oddPulse r (11*g)=decide (g%2=1) := by
  let f : Echo.Feed := ⟨Payload.Cut.tap r,fun _ => false,fun _ => false,fun _ => false⟩
  have q (t : Nat) : oddPulse r t=(Echo.registers f t).odd := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [oddPulse,Echo.registers,show f.clock=Payload.Cut.tap r from rfl,ih]
      cases Payload.Cut.tap r t <;> rfl
  rw [q,Echo.boundary (show Echo.Timely f c b (11*g) from h)]
  rfl

theorem pair_report (h : timely r c b (22*i)) (s : Cursor.State) :
    report r s (22*i)=some (readAt r (walk s (22*i)) (22*i) (turn c b (22*i))) := by
  have q : oddPulse r (22*i)=false := by
    rw [show 22*i=11*(2*i) by omega] at h ⊢
    rw [parity h,decide_eq_false (by omega)]
  rw [report,h _ (Nat.le_refl _),Payload.pulse,if_pos (by omega),q]
  simp

theorem silent_tick (h : timely r c b t) (s : Cursor.State) (l : t%22≠0) :
    report r s t=none := by
  rw [report,h _ (Nat.le_refl _),Payload.pulse]
  by_cases p : t%11=0
  · obtain ⟨g,rfl⟩ : ∃g,t=11*g := ⟨t/11,by omega⟩
    rw [if_pos p,parity h,decide_eq_true (by omega)]
    rfl
  rw [if_neg p]
  by_cases d : t%11=1 <;> simp [d]

theorem on_time (a : room n (m+1) c) (v : Stream) (h : active (m+1) c b t) :
    timely (run (row n m c b v)) c b t :=
  fun _ l => clock a v (h.imp_right (by omega))

theorem every_tick (a : prepared n m c b v) (p : 2*(m+1)≤c) (h : active (m+1) c b t) :
    report (run (row n m c b v)) (startAt n m c) t=
      if t%22=0 then some (wanted c m b v (t/11)) else none := by
  have y := on_time a.1 v h
  by_cases e : t%22=0
  · obtain ⟨i,rfl⟩ : ∃i,t=22*i := ⟨t/22,by omega⟩
    rw [if_pos e,pair_report y]
    have q : 22*i=delay c*(i/c)+22*(i%c) := by
      rw [delay,Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]
    have z : 22*i/11=group c (i%c) (i/c) := by
      unfold group
      rw [Nat.mul_assoc]
      have u := Nat.div_add_mod i c
      omega
    rw [z,q,pair_lookup a p (Nat.mod_lt i (by omega))]
  rw [if_neg e,silent_tick y _ e]

theorem heads (a : prepared n m c b v) (p : 2*(m+1)≤c) (l : openGroup c (m+1) b (2*i)) :
    ∃x y,report (run (row n m c b v)) (startAt n m c) (22*i)=some (x,y) ∧
      x.length=6 ∧ y.length=6 ∧
      ∀u<6,(source (input c m b v) (12*i+u)).tape.head?=x[u]? ∧
        (source (input c m b v) (12*i+6+u)).tape.head?=y[u]? := by
  have h : active (m+1) c b (22*i) := l.imp_right (by unfold stopTime;omega)
  have q : openGroup c (m+1) b (2*i+1) := l.imp_right (by unfold finalGroup;omega)
  refine ⟨want c m b v (2*i),want c m b v (2*i+1),?_,six ..,six ..,?_⟩
  · rw [every_tick a p h,if_pos (by omega),show 22*i/11=2*i by omega];rfl
  intro u f
  rw [show 12*i+6=6*(2*i+1) by omega,show 12*i=6*(2*i) by omega]
  exact ⟨ordinary a.1 v l f,ordinary a.1 v q f⟩

theorem after_edit (a : room n (m+1) c) (v : Stream) (j d t : Nat) :
    timely (edit n m c true v j d) c true t := by
  intro u _
  rw [Payload.Cut.tap,insulated a]
  exact clock a v (.inl rfl)

theorem changed_report (a : prepared n m c true v) (p : 2*(m+1)≤c) (l : j≤m) (k d : Nat) :
    let t := delay c*k+22*j
    let x := if d≤delay c*k then !v j else v j
    report (edit n m c true v j d) (startAt n m c) t=
      some (compose (stage k) (turn c true t) true x) := by
  dsimp only
  have h : edit n m c true v j d (delay c*k+22*j) (site n m c k)=true := by
    rw [previous _ _ _ _ _ _ _ _ (by rw [time_eq];omega)]
    exact gate a l k
  have y : delay c*k+22*j=22*(c*k+j) := by rw [delay,Nat.mul_assoc,Nat.mul_add]
  rw [y,pair_report (after_edit a.1 v j d _),←y,pair_hit p l k h,intervened a l]

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

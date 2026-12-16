import Rule30.DoubleRelayRenewReach
import Rule30.DoubleRelayDialRun
import Rule30.DoubleRelayBadgePeriodic

/-! Queue templates for the five-state compiler. Each nonempty state
stores two decisions. State zero always represents the empty queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def ticket (p : Nat) (w : Option Bits) := (w.map (Dial.labelOf p)).getD 0

def get (p : Nat) (q : State) : Option Bits :=
  if q=0 then none else some (Dial.pairOf p q)

theorem decodeTicket (p : Nat) (w : Option Bits) : get p (ticket p w)=w := by
  cases w with
  | none => rfl
  | some z =>
    change get p (Dial.labelOf p z)=_
    rw [get,if_neg (show Dial.labelOf p z≠0 from nonzero _),Dial.inverse]

theorem encodeTicket (p : Nat) (q : State) : ticket p (get p q)=q := by
  unfold get
  by_cases e : q=0
  · subst q;rfl
  rw [if_neg e]
  change Dial.labelOf p (Dial.pairOf p q)=_
  have a : pack (unpack q)=q := by clear p;decide +revert +kernel
  unfold Dial.labelOf Dial.pairOf Dial.orient
  split <;> exact a

theorem emptyTicket (p : Nat) (w : Option Bits) : ticket p w=0 ↔ w=none := by
  cases w with
  | none => simp [ticket]
  | some z =>
    change Dial.labelOf p z=0 ↔ _
    exact iff_of_false (nonzero _) (by simp)

def text (d m : Word) (f : Route) (p : Nat) (w : Option Bits) :=
  (w.map (fun z => queue d m f z p)).getD []

def page (s : Supply) (f : Route) (i : Nat) (q : State) :=
  let p := i%phases s.later
  text (Fresh.old s (i/phases s.later)) s.later f p (get p q)

def transition (m : Word) (f : Route) (p : Nat) (w : Option Bits) :=
  if p+1=phases m then ticket 0 (w.bind f) else ticket (p+1) w

def move (m : Word) (f : Route) (i : Nat) (q : State) :=
  let p := i%phases m
  transition m f p (get p q)

variable (s : Supply) (f : Route)

theorem shapes (k p : Nat) (w : Option Bits) (l : p<phases s.later) :
    let i := Dial.atTurn s k p
    let q := ticket p w
    page s f i q=text (Fresh.old s k) s.later f p w ∧
      move s.later f i q=transition s.later f p w ∧
      Badge.rule (tag s.later f) i=rule s.later f p := by
  dsimp only [page,move]
  rw [(Dial.turn s k p l).1,(Dial.turn s k p l).2,decodeTicket]
  refine ⟨rfl,rfl,?_⟩
  change rule s.later f (Dial.atTurn s k p%phases s.later)=_
  rw [(Dial.turn s k p l).2]

theorem endText (k : Nat) (w : Option Bits) :
    text (Fresh.old s k) s.later f (phases s.later) w=
      text (Fresh.old s (k+1)) s.later f 0 (w.bind f) := by
  cases w with
  | none => rfl
  | some z =>
    change queue _ _ _ _ _=_
    rw [finish,again,show (some z).bind f=f z by rfl,
      show Fresh.old s (k+1)=s.later by simp [Fresh.old]]
    cases f z <;> rfl

theorem progress (k p : Nat) (w : Option Bits) (l : p<phases s.later) :
    let i := Dial.atTurn s k p
    page s f (i+1) (transition s.later f p w)=text (Fresh.old s k) s.later f (p+1) w := by
  dsimp only
  by_cases a : p+1=phases s.later
  · rw [transition,if_pos a,show Dial.atTurn s k p+1=Dial.atTurn s (k+1) 0 by
      unfold Dial.atTurn;rw [Nat.mul_succ];omega,
      (shapes s f _ _ _ (Dial.pos s)).1,a,endText]
  rw [transition,if_neg a,show Dial.atTurn s k p+1=Dial.atTurn s k (p+1) by
    unfold Dial.atTurn;omega,(shapes s f _ _ _ (by omega)).1]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew

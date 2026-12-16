import Rule30.DoubleRelayFreshReach

/-! Each of the four generated pairs has its own final high in the
six payload positions. Its ordinary cyclic tag rule may issue a
fresh round or let the queue drain after padding. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

abbrev Route := Bits → Option Bits

def again (m : Word) (f : Route) (z : Bits) :=
  ((f z).map (start m)).getD []

def issue (m : Word) (f : Route) (i : Nat) : Word :=
  if i=2 ∨ i=3 then [] else
    blanks (6-(payload (target i)).length)++again m f (target i)

def body (m : Word) (f : Route) (z : Bits) (i : Nat) :=
  if i<(payload z).length then (payload z).drop i else blanks (6-i)++again m f z

def rule (m : Word) (f : Route) (p : Nat) :=
  if p<m.length+8 then Fresh.rule m p else issue m f (p-(m.length+8))

def tag (m : Word) (f : Route) : CTS.Program :=
  ⟨phases m,by unfold phases;omega,fun i => rule m f i.val⟩

def queue (d m : Word) (f : Route) (z : Bits) (p : Nat) :=
  if p<m.length+8 then Fresh.queue d m z p else body m f z (p-(m.length+8))

def spin (f : Route) (z : Bits) : Nat → Option Bits
  | 0 => some z
  | k+1 => (spin f z k).bind f

def source (s : Supply) (f : Route) (z : Bits) :=
  iterateSource CTS.next (CTS.initial (tag s.later f) (start s.initial z))

theorem begin (m : Word) (f : Route) (z : Bits) : body m f z 0=payload z := by
  rw [body,if_pos (by cases z;decide +revert)]
  rfl

theorem arm (m : Word) (f : Route) (z : Bits) (i : Nat) (u : i<6) :
    Serial.pop (issue m f i) (body m f z i)=body m f z (i+1) ∧
      (body m f z i).head?=some (decide (z=target i)) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases z with ⟨a,b⟩
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem before (d m : Word) (f : Route) (z : Bits) (p : Nat) (l : p≤m.length+8) :
    queue d m f z p=Fresh.queue d m z p := by
  by_cases e : p<m.length+8
  · rw [queue,if_pos e]
  rw [show p=m.length+8+0 by omega,(transfer _ _ _ _).1,queue,
    if_neg (by omega),show m.length+8+0-(m.length+8)=0 by omega,begin,bodyStart]

theorem finish (d m : Word) (f : Route) (z : Bits) :
    queue d m f z (phases m)=again m f z := by
  rw [queue,if_neg (by unfold phases;omega),show phases m-(m.length+8)=6 by unfold phases;omega,
    body,if_neg (Nat.not_lt.mpr (size z))]
  rfl

theorem advance (d m : Word) (f : Route) (z : Bits) (e : d.length=m.length) (p : Nat)
    (u : p<phases m) : queue d m f z p≠[] ∧
      Serial.pop (rule m f p) (queue d m f z p)=queue d m f z (p+1) := by
  by_cases a : p<m.length+8
  · rw [before _ _ _ _ _ (by omega),before _ _ _ _ _ (by omega),rule,if_pos a]
    exact Fresh.advance d m z e p u
  have v := arm m f z (p-(m.length+8)) (by unfold phases at u;omega)
  simp only [rule,queue,if_neg a,if_neg (by omega : ¬p+1<m.length+8),
    show p+1-(m.length+8)=p-(m.length+8)+1 by omega]
  exact ⟨fun h => by have e := v.2;rw [h] at e;contradiction,v.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew

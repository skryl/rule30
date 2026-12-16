import Rule30.TagRelayApexLampLine

/-! The original sender and the receiver have independent pins.
All requested packets are genuine generated data. Only the receiver
is exposed to the erasures, after those source packets have left. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Line
open Serial (Edits)
open Retry (block flag delivered sent)
set_option Elab.async false

def pin (z : Nat → Row) (d n : Nat) := z (d+Live.callAt n) 42512

variable {r z : Nat → Row} {d w t : Nat} {b : Bool} {e : Edits}

theorem Sender.onward (s : Sender r b) (t : Nat) :
    r (662650+t)=run (r 662650) t := by
  rw [show 662650=120972+541678 by decide,Nat.add_assoc,s.live,s.live,run_add]

theorem Sender.sent (s : Sender r b) : pin r 0=sent (r 662650) Serial.quiet := by
  funext n
  rw [pin,Nat.zero_add,Live.callAt,s.onward,Retry.raw,Retry.pin]

theorem Sender.payload (s : Sender r b) (k : Nat) :
    block (pin r 0) (k+1)=if b then flag else Retry.data false := by
  rw [s.sent,train s.prepared]
  cases b <;> rfl

theorem Link.delivered (g : Link r z d w) (e : Edits) (n : Nat)
    (h : Live.callAt n≤w) :
    pin (feed z d e) d n=delivered (r 662650) e n := by
  rw [pin,g.read _ (by unfold Live.callAt;omega) _ (by omega),Live.callAt,feed,
    if_neg (by omega),Nat.zero_add,Nat.add_sub_cancel_left,Lamp.sample]

theorem Link.channel (g : Link r z d w) (s : Sender r b) (n : Nat)
    (h : Live.callAt n≤w) : pin z d n=pin r 0 n := by
  have u := g.delivered Serial.quiet n h
  rw [g.raw] at u
  rw [u,s.sent,get s.prepared,emit s.prepared]
  rfl

theorem Link.packet (g : Link r z d w) (s : Sender r b) (k : Nat)
    (h : Live.callAt (5*k+8)≤w) :
    block (pin z d) (k+1)=block (pin r 0) (k+1) ∧
      block (pin r 0) (k+1)=if b then flag else Retry.data false := by
  refine ⟨?_,s.payload k⟩
  have a (n : Nat) (l : n≤5*k+8) := g.channel s n
    (by unfold Live.callAt Retry.tick at *;omega)
  rw [Retry.block,Retry.block,a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)]

theorem Link.accepts (g : Link r z d w) (s : Sender r b) (l : Retry.Erasures e)
    (dense : Bool) (t : Nat) (h : t-d+147852≤w) :
    test (feed z d e) dense t ↔ b=true ∧ e 0=none ∧
      ∃k,t=d+Live.showAt k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [g.reports s _ _ _ h]
  have v : Retry.fired b e=true ↔ b=true ∧ e 0=none := by
    have u := l 0
    cases b <;> cases a : e 0 with
    | none => simp [Retry.fired,a]
    | some c => cases c <;> simp_all [Retry.fired]
  have p (k : Nat) : block (Retry.delivered (r 662650) e) (k+1)=flag ↔
      Retry.fired b e=true ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
    have q := Retry.accepts b l (k+1)
    rw [(Retry.frame _ _ _).2.2.1,Retry.hit,decide_eq_true_eq,
      show 5*(k+1)+1=5*k+6 by omega,show 5*(k+1)+2=5*k+7 by omega] at q
    rw [get s.prepared,q]
    simp
  constructor
  · rintro ⟨k,a,c,y⟩
    exact ⟨(v.mp c).1,(v.mp c).2,k,a,((p k).mp y).2⟩
  rintro ⟨c,y,k,a,q⟩
  have f := v.mpr ⟨c,y⟩
  exact ⟨k,a,f,(p k).mpr ⟨f,q⟩⟩

theorem Link.ordinary (g : Link r z d w) (s : Sender r b)
    (dense : Bool) (t : Nat) (h : t-d+147852≤w) :
    test z dense t ↔ b=true ∧ ∃k,t=d+Live.showAt k := by
  have l : Retry.Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  have a := g.accepts s l dense t h
  rw [g.raw] at a
  simpa [Serial.quiet] using a

theorem Link.reject (g : Link r z d w) (s : Sender r false) (e : Edits)
    (dense : Bool) (t : Nat) (h : t-d+147852≤w) :
    ¬test (feed z d e) dense t := by
  rw [g.reports s _ _ _ h]
  simp [Retry.fired]

end Rule30.TagRelay.Apex.Pin.Lamp.Line

import Rule30.LampStopMeterLiveSignal
import Rule30.LampStopMeterDispatchCarry

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000

/-!
A physical field with an independent pre-job, charge and post-job in
each slot. The startup switch and all later unselected switches remain
independent of the data. Every traversed charge sees the carry generated
by all preceding instructions on that same run.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth

namespace Tap
open Carry Shadow.Control

variable {x : Row} {e i m : Nat} {b c : Bool} {u w : List Bool}

theorem advance (p : Entry x (e+width u) i c) (s : Installed x (e+width u) (u++w))
    (r : Works (register c) (register b) u m) :
    Entry x e (i+m) b ∧ Installed x e w := by
  constructor
  · intro d
    obtain ⟨n,l,a,h⟩ := p d
    have t := s.2 n
    rw [pack] at t
    have f := elapsed r a h t
    rw [show n+(e+width u)=n+width u+e by omega] at f
    exact ⟨_,by omega,by omega,f⟩
  · have h := s.1
    rw [count] at h
    refine ⟨by omega,?_⟩
    intro n
    have t := s.2 n
    rw [pack] at t
    rw [←endStock t]
    funext j
    rw [drop,line,drop,line]
    congr 1
    omega

end Tap

namespace Dispatch

variable {L M k m : Nat} {p q : Bits}

def arrival (f : Program L) (m k : Nat) : Registers :=
  if m=k then ⟨true,4⟩ else
    let v := incoming f k (m-(k+1))
    ⟨v.data,v.pulses+8⟩

theorem arrived (f : Program L) (h : Selected p q m) (l : k≤m) :
    let v := arrival f m k
    Tap.Entry (board f p q) (edge L k+L) v.pulses v.data ∧
    Tap.Installed (board f p q) (edge L k+L) (trail f p q k) := by
  constructor
  · rw [arrival]
    by_cases a : m=k
    · subst m
      rw [if_pos rfl]
      intro v
      have t := start h (segment (f:=f) (g:=labels p q) (n:=v+2) rfl)
      rw [show v+2+edge L (k+1)=v+2+152+(edge L k+L) by rw [next];omega] at t
      exact ⟨_,by omega,by omega,t⟩
    rw [if_neg a]
    intro v
    obtain ⟨n,t,g,u⟩ := entry (k:=k) f h (m-(k+1)) (by omega) v
    have d := segment (f:=f) (g:=labels p q) (n:=n) (k:=k) rfl
    have z := elapsed (relay _ _ _) g u (packet (h.2.2 k (by omega)) d)
    rw [extent,show n+edge L (k+1)=n+152+(edge L k+L) by rw [next];omega] at z
    exact ⟨_,by omega,by omega,z⟩
  · refine ⟨by rw [trail,count,Job.span,length,edge];omega,?_⟩
    intro n
    have g : Quiet p q (labels p q) k := fun j e => selected h j (by omega)
    rw [board,trail,pack,instruction (k:=k) (by omega),dormant g (by omega)]

def bundle (f : Program L) (b : Bits) (g : Program M) : Program (L+(172+M)) :=
  fun j => join (f j) (join (Charge.job (b j)) (g j))

def incomingCharge (f : Program L) (b : Bits) (g : Program M) (m k : Nat) :=
  let a := arrival (bundle f b g) m k
  compose a ((f k).act a.data)

def chargeEdge (L M k : Nat) := edge (L+(172+M)) k+(172+M)

def leaving (f : Program L) (b : Bits) (g : Program M) (k : Nat) (c : Bool) :=
  let y := (g k).act c
  compose y (follow (bundle f b g) k y.data)

theorem feeding (f : Program L) (b : Bits) (g : Program M) (h : Selected p q m) (l : k≤m) :
    let y := incomingCharge f b g m k
    let z := leaving f b g k y.data
    let F := bundle f b g
    let u := (g k).word ++ route F p q k
    Tap.Entry (board F p q) (chargeEdge L M k) y.pulses y.data ∧
      Tap.Installed (board F p q) (chargeEdge L M k) (Charge.word (b k)++u) ∧
      Works (register y.data) (register z.data) u z.pulses := by
  let F := bundle f b g
  obtain ⟨t,u⟩ := arrived F h l
  let z := (g k).word ++ route F p q k
  have e : edge (L+(172+M)) k+(L+(172+M))=chargeEdge L M k+width (f k).word := by
    rw [Job.span,chargeEdge];omega
  have r : trail F p q k=(f k).word++(Charge.word (b k)++z) := by
    simp only [trail,F,bundle,join,Charge.job,z,List.append_assoc]
  rw [e] at t u
  rw [r] at u
  obtain ⟨a,d⟩ := Tap.advance t u ((f k).sound _)
  exact ⟨a,d,Works.follow ((g k).sound _) (routes F p q k _)⟩

theorem charge (f : Program L) (b : Bits) (g : Program M) (h : Selected p q m) (l : k≤m) :
    let y := incomingCharge f b g m k
    let z := leaving f b g k y.data
    Charge.Outcome (board (bundle f b g) p q) (chargeEdge L M k)
      y.pulses y.data (b k) z.pulses z.data := by
  obtain ⟨a,d,r⟩ := feeding f b g h l
  exact Charge.effect a d r

end Dispatch
end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

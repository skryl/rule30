import Rule30.TrackLyricWestProbeConsole

/-! The running countdown supplies the end tag. Completion is
detected at the port. Neither the depth nor the duration of the
echo phase is passed to the update. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

def active (v : Bank) (g : Nat → Pair) (D u : Nat) :=
  Mode.listen (D-u) (age g D u) (save g D u) (run v g D u)
def response (p : CTS.Program) (v : Bank) (g : Nat → Pair) (D u : Nat) :=
  if port .done g D u then
    if test g D u then Mode.off
    else prepare (wait p (save g D u/2)-age g D u) (run v g D u)
  else active v g D u

variable {p : CTS.Program} {f : Nat → Pair} {b v : Bank} {N T D u : Nat}

theorem packetAt (g : Nat → Pair) (D u : Nat) :
    packet (D-u) (g u)=source g D (u+1) := by
  rw [packet,source]
  by_cases l : u<D
  · rw [if_neg (by omega),if_pos l]
    simp only [show (D-u=1) ↔ (u+1=D) by omega]
  rw [if_pos (by omega),if_neg l]

theorem tagged (g : Nat → Pair) (D u : Nat) :
    tag (ideal g D 0 u).msg=finish g D u := rfl

theorem processPacket (p : CTS.Program) (v : Bank) (g : Nat → Pair) (D u : Nat) :
    advance p (g u) (active v g D u)=response p v g D (u+1) := by
  rw [active,advance,packetAt,←run]
  have za : age g D (u+1)=(if finish g D (u+1) then 0 else age g D u+1) := rfl
  have zb : save g D (u+1)=(if port .occupied g D (u+1) then age g D (u+1) else save g D u) := rfl
  rw [portCell,tagged,show D-u-1=D-(u+1) by omega,←za]
  have e : (ideal g D 0 (u+1)).echo .occupied=port .occupied g D (u+1) := rfl
  rw [e,←zb,poll]
  rw [portCell]
  rfl

theorem processAt (e : process p f b N (T-D)=.listen D 0 0 (reset v))
    (l : beginTime p N≤T-D) (z : 0<D) (m : u<D+lag D) :
    process p f b N (T-D+u)=active v (feed f T D) D u := by
  induction u with
  | zero => rw [Nat.add_zero,e];rfl
  | succ u ih =>
    have h : port .done (feed f T D) D (u+1)≠true := mt (done _ z _).mp (Nat.ne_of_lt m)
    rw [←Nat.add_assoc,advanceAt f b (by omega),ih (by omega)]
    change advance p (feed f T D u) _=_
    rw [processPacket,response,if_neg h]

theorem previous (a : enter p f b N T D) (z : 0<D) :
    0<T+lag D ∧ process p f b N (T+lag D-1)≠.off := by
  obtain ⟨l,m,v,e⟩ := a
  refine ⟨by omega,?_⟩
  rw [show T+lag D-1=T-D+(D+lag D-1) by omega,processAt e l z (by omega)]
  intro h
  contradiction

theorem final (a : enter p f b N T D) (z : 0<D) :
    ∃y,process p f b N (T+lag D)=
      if yes f ⟨T,D⟩ then .off else prepare (delay p f ⟨T,D⟩) y := by
  obtain ⟨l,m,v,e⟩ := a
  let g := feed f T D
  let u := D+lag D-1
  have c : u+1=D+lag D := by unfold u;omega
  have h : port .done g D (D+lag D)=true := (done _ z _).mpr rfl
  refine ⟨run v g D (D+lag D),?_⟩
  rw [show T+lag D=T-D+u+1 by omega,advanceAt f b (by omega),
    processAt e l z (by omega)]
  change advance p (g u) _=_
  rw [processPacket,c,response,if_pos h]
  rfl

theorem finishLive (a : enter p f b N T D) (z : 0<D) (h : yes f ⟨T,D⟩=false) :
    ∃y,process p f b N (T+lag D)=prepare (delay p f ⟨T,D⟩) y := by
  obtain ⟨y,e⟩ := final a z
  exact ⟨y,by rw [e,h];rfl⟩

theorem finishOff (a : enter p f b N T D) (z : 0<D) (h : yes f ⟨T,D⟩=true) :
    ring p f b N (T+lag D) := by
  obtain ⟨u,v⟩ := previous a z
  obtain ⟨_,e⟩ := final a z
  exact ⟨u,v,by rw [e,h];rfl⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid

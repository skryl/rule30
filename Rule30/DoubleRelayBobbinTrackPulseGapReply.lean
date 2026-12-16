import Rule30.DoubleRelayBobbinTrackPulseGapEdit

/-! The second pulse may be vetoed by the first computation. The
ordinary gate lands in phase one of the B75 receiver on both branches. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
open ForwardLoom.B75.Pulse (packet bits valid mask change closed sample bound nextBit)
set_option Elab.async false

variable {p : Plan} {X : Nat → Row} {x : Row} {t : Nat} {b : Bool}

def block (x : Row) := data x && (x 4 ^^ (x 5 || x 6))

theorem enter (h : Idle x) (r : x 0=false) (a : step x 0=true) :
    valid (block x) 1 (packet (step (step x))) := by
  have v : step x 1=true := by
    change localRule (x 0) (x 1) (x 2)=true
    rw [r,h.1,h.2]
    rfl
  have w : step x 2=true := by
    change localRule (x 1) (x 2) (x 3)=true
    rw [h.1,h.2]
    rfl
  change (ForwardLoom.B75.Pulse.mask (block x) 1).testBit
    (bits (localRule (step x 0) (step x 1) (step x 2))
      (localRule (step x 1) (step x 2) (step x 3))
      (localRule (step x 2) (step x 3) (step x 4))
      (localRule (step x 3) (step x 4) (step x 5))
      (localRule (step x 4) (step x 5) (step x 6)))=true
  rw [a,v,w]
  change (ForwardLoom.B75.Pulse.mask (x 3 && (x 4 || x 5) && (x 4 ^^ (x 5 || x 6))) 1).testBit
    (bits false (localRule true true (localRule (x 2) (x 3) (x 4)))
      (localRule true (localRule (x 2) (x 3) (x 4)) (localRule (x 3) (x 4) (x 5)))
      (localRule (localRule (x 2) (x 3) (x 4)) (localRule (x 3) (x 4) (x 5))
        (localRule (x 4) (x 5) (x 6)))
      (localRule (localRule (x 3) (x 4) (x 5)) (localRule (x 4) (x 5) (x 6))
        (localRule (x 5) (x 6) (x 7))))=true
  rw [h.2]
  generalize x 3=c, x 4=d, x 5=e, x 6=g, x 7=j
  revert c d e g j
  decide +kernel

theorem Follows.answer (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true)
    (v : valid b 1 (packet (X (t+2)))) : X (t+8) 2=(!b) := by
  have climb (i : Nat) (l : i≤6) : valid b (1+i) (packet (X (t+2+i))) := by
    induction i with
    | zero => exact v
    | succ i ih =>
      have z := ForwardLoom.B75.Pulse.closed b ⟨1+i,by omega⟩ ⟨_,bound (X (t+2+i))⟩ (X (t+2+i) 6) (ih (by omega))
      have h := f.near (t+2+i) (free a (by omega) (by omega) (by omega) (by omega))
      have u : packet (X (t+2+i+1))=packet (step (X (t+2+i))) := by
        rw [packet,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
        rfl
      rw [Nat.add_succ (t+2) i,u,change,(f.actual g _).center,
        high a (by omega) (by omega) (by omega)]
      change valid b (1+i+1) (ForwardLoom.B75.Pulse.changed (packet (X (t+2+i)))
        (ForwardLoom.B75.Pulse.clock (1+i)) (X (t+2+i) 6)) at z
      rw [show ForwardLoom.B75.Pulse.clock (1+i)=true by
        unfold ForwardLoom.B75.Pulse.clock; exact decide_eq_true (by omega)] at z
      exact z
  rw [←nextBit (X (t+8))]
  exact (sample b ⟨_,bound _⟩ (climb 6 (by decide))).2

theorem answer (g : p.Installed x) (a : p.ask t=true) :
    run x (t+8) 2=(!block (run x t)) := by
  have f := ordinary p x
  exact f.answer g a (enter (f.primary g a) ((f.actual g t).center.trans (low a))
    ((f.actual g (t+1)).center.trans (high a (by omega) (by omega) (by omega))))

theorem Follows.again (f : p.Follows X) (g : p.Installed (X 0)) (a : p.ask t=true) :
    mark X (t+8) ↔ p.pair=true ∧ X (t+8) 2=true := by
  rw [f.announcement g]
  constructor
  · rintro (u|⟨s,v,_,_,w⟩)
    · have := isolated a u
      omega
    · exact ⟨v,by simpa [show s=t by omega] using w⟩
  rintro ⟨v,w⟩
  exact Or.inr ⟨t,v,a,rfl,w⟩

theorem again (g : p.Installed x) (a : p.ask t=true) :
    mark (run x) (t+8) ↔ p.pair=true ∧ block (run x t)=false := by
  rw [(ordinary p x).again g a,answer g a,Bool.not_eq_true']

theorem veto (g : p.Installed x) (a : p.ask t=true) (r : p.pair=true) :
    mark (changed x t false) (t+8) := by
  obtain ⟨f,w,_⟩ := alternate g a false
  have z : valid false 1 (packet (changed x t false (t+2))) := by
    obtain ⟨u,v⟩ := f.latch w a
    rw [packet,u,v,changed,trial.atDate,write,if_pos rfl]
    exact (by decide +kernel : ∀i j : Bool,(ForwardLoom.B75.Pulse.mask false 1).testBit (bits false false false i j)=true) _ _
  exact (f.again w a).mpr ⟨r,f.answer w a z⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan

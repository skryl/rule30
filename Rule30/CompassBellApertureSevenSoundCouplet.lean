import Rule30.CompassBellApertureSevenSoundTwo

/-! The moving packet passes the 13-tick oscillator. The two
consecutive lows and two neighboring lows occur together at the
first loss of phase, with a high input on the preceding tick. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Stage Lower)

private def fit (k : Nat) (d : Stage) : Bool :=
  decide (10≤d.width) && d.free.all (fun v =>
    if k=0 then !(d.val v).testBit 8 && !(d.val v).testBit 9
    else (d.val v).testBit 9 == pulse (11+(99-k)))

private def samples : Nat → Stage → List Stage → Bool
  | 0,d,_ => fit 0 d
  | _+1,_,[] => false
  | k+1,d,e::es => fit (k+1) d && samples k e es

private theorem measured {x : Row} {t k : Nat} {d : Stage} {ds : List Stage}
    (l : Lower x (-41) t) (h : d.holds x (-41)) (e : Canal.check t d ds=true)
    (a : samples k d ds=true) (n : k≤99) :
    (∀i<k,run x i (-31)=pulse (11+(99-k+i))) ∧ Two.alarm.fires (run x k) := by
  induction k generalizing x t d ds with
  | zero =>
    obtain ⟨v,hv,q⟩ := h
    rw [samples,fit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have g := a.2 v hv
    rw [if_pos rfl,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at g
    exact ⟨fun _ z => by omega,(alarm_iff x).mpr
      ⟨(q 8 (by omega)).symm.trans g.1,(q 9 (by omega)).symm.trans g.2⟩⟩
  | succ k ih =>
    cases ds with
    | nil => contradiction
    | cons f fs =>
      rw [Canal.check,Bool.and_eq_true] at e
      rw [samples,Bool.and_eq_true] at a
      obtain ⟨_,g,u⟩ := Stage.advance l h e.1
      obtain ⟨p,q⟩ := ih g u e.2 a.2 (by omega)
      rw [show k+1=1+k by omega,run_add]
      refine ⟨?_,q⟩
      intro i z
      cases i with
      | zero =>
        obtain ⟨v,hv,r⟩ := h
        have w := a.1
        rw [fit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
        have c := w.2 v hv
        rw [if_neg (by omega),beq_iff_eq] at c
        rw [show 99-(1+k)+0=99-(k+1) by omega]
        exact (r 9 (by omega)).symm.trans c
      | succ i =>
        rw [show i+1=1+i by omega,run_add,show 99-(1+k)+(1+i)=99-k+i by omega]
        exact p i (by omega)

theorem passage {x : Row} (h : Canal.Pulse x 0) :
    (∀i<99,run x i (-31)=pulse (11+i)) ∧ Two.alarm.fires (run x 99) := by
  have yes : samples 99 Canal.start Canal.crossing=true := by decide +kernel
  have g := measured h.1.west h.ready Canal.crossed yes (Nat.le_refl _)
  simpa only [Nat.sub_self,Nat.zero_add] using g

end Rule30.Watched.Control.Seven.Edge.Sound.Two

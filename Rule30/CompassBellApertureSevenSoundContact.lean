import Rule30.CompassBellApertureSevenSoundOscillator

/-! Exact gating during the transfer between adjacent stations. At
the last 1110 before a break, the fourth eastern cell goes low.
Changing this one cell back to high permanently locks the station.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Stage Lower)
open Packet (Has)

private def localCheck (k : Nat) (d : Stage) : Bool :=
  if k=0 then decide (11≤d.width) && d.free.all (fun v => d.val v%2048==0x5f4)
  else if k%13=0 then decide (3<d.width) && d.free.all (fun v => (d.val v).testBit 3)
  else true

private def samples : Nat → Stage → List Stage → Bool
  | 0,d,_ => localCheck 0 d
  | _+1,_,[] => false
  | k+1,d,e::es => localCheck (k+1) d && samples k e es

private theorem measured {x : Row} {b : Int} {t k : Nat} {d : Stage} {ds : List Stage}
    (l : Lower x b t) (h : d.holds x b) (e : Canal.check t d ds=true)
    (a : samples k d ds=true) :
    (∀ i<k,(k-i)%13=0 → run x i (b+4)=true) ∧ Has (run x k) (b+1) 11 0x5f4 := by
  induction k generalizing x t d ds with
  | zero =>
    obtain ⟨v,hv,q⟩ := h
    rw [samples,localCheck,if_pos rfl,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have u : d.val v%2^11=0x5f4 := beq_iff_eq.mp (a.2 _ hv)
    refine ⟨fun _ z => by omega,?_⟩
    intro i p
    rw [←u,Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and]
    exact q i (by omega)
  | succ k ih =>
    cases ds with
    | nil => contradiction
    | cons f fs =>
      rw [Canal.check,Bool.and_eq_true] at e
      rw [samples,Bool.and_eq_true] at a
      obtain ⟨_,g,u⟩ := Stage.advance l h e.1
      obtain ⟨p,q⟩ := ih g u e.2 a.2
      rw [show k+1=1+k by omega,run_add]
      refine ⟨?_,q⟩
      intro i z y
      cases i with
      | zero =>
        obtain ⟨v,hv,r⟩ := h
        have w := a.1
        rw [localCheck,if_neg (by omega),if_pos (by omega),Bool.and_eq_true,decide_eq_true_eq,
          List.all_eq_true] at w
        rw [run,show b+4=b+1+↑(3:Nat) by omega,←r 3 w.1,w.2 _ hv]
      | succ i =>
        rw [show i+1=1+i by omega,run_add]
        exact p i (by omega) (by omega)

theorem lastPulse {x : Row} {b : Int} (h : Canal.Pulse x (b+41)) :
    (∀ i<118,(118-i)%13=0 → run x i (b+4)=true) ∧
    Lower (run x 118) b 0 ∧ run x 118 (b+4)=false ∧
    Canal.Locked (trial (run x 118) (b+4) true) b 0 := by
  have yes : samples 118 Canal.start Canal.crossing=true := by decide +kernel
  obtain ⟨p,a⟩ := measured h.1.west h.ready Canal.crossed yes
  have q := (h.transfer.1.1 118 (by decide)).1
  rw [Int.add_sub_cancel] at p a q
  have z : Lower (run x 118) b 0 := q.phase (by decide)
  refine ⟨p,z,?_,?_,1532,by decide,?_⟩
  · rw [show b+4=b+1+↑(3:Nat) by omega,←a 3 (by decide)];rfl
  · intro i
    rw [trial,if_neg (by omega),z]
  have y : ∀ i : Fin 11,(1532:Nat).testBit i.val=
      if i.val=3 then true else (0x5f4:Nat).testBit i.val := by decide +kernel
  intro i u
  simp only [trial,show b+1+↑i=b+4 ↔ i=3 by omega,←a i u]
  exact y ⟨i,u⟩

end Rule30.Watched.Control.Seven.Edge.Sound

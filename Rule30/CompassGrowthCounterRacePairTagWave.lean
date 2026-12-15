import Rule30.CompassGrowthCounterRaceCancelCode

/-!
All phase-two arrivals agree on their next head read. They also
share a twelve-tick observation of site 4, including a first 111.
The last three bits for site 4 require narrower prefix masks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Queue.Flare (Valid Wave Band back bit)
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)

def Incoming (z : Row) := Wave z (Queue.Flare.site 0) 2
def sample (s : Nat) := (0x1c42 : Nat).testBit s

private def trim : Nat → Nat
  | 0 => 0xcec6cec6
  | 1 => 0x45454545
  | 2 => 0x41414041
  | 3 => 0x6062406
  | 4 => 0x10101110
  | 5 => 0xa080a080
  | 6 => 0x20202
  | 7 => 0x44044004
  | 8 => 0x40404040
  | 9 => 0x4040404
  | 10 => 0x40404000
  | 11 => 0x40004
  | _ => 0x20002000

private def center (t : Nat) : Int := 8-↑(t/2)
private def angle (t : Nat) := Queue.Flare.phase (2+t)

private theorem valid (n : Nat) (h : n<12) :
    Valid (angle n) (decide (n%2=1)) 5 (trim n) (trim (n+1)) := by
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨
      n=10 ∨ n=11 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {z : Row} {t : Nat}

private theorem trim_run (a : Incoming z) (h : t≤12) :
    Band (run z t) (center t) (angle t) 5 (trim t) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    have g := (ih (by omega)).next (valid _ h)
    rw [show center t-back (decide (t%2=1))=center (t+1) by
      unfold center back;split <;> simp_all only [decide_eq_true_eq] <;> omega] at g
    apply g.phase
    unfold angle Queue.Flare.phase back
    split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem Incoming.read (a : Incoming z) : step z 8=false := by
  have f := (by decide +kernel : ∀i : Fin 32,(trim 1).testBit i.val=true → i.val.testBit 0=false)
    ⟨word _ _ 5,short ..⟩ (trim_run a (by decide : 1≤12)).2
  dsimp only at f
  rw [word_bit _ _ (by decide)] at f
  exact f

theorem Incoming.column (a : Incoming z) (h : t≤12) : run z t 4=sample t := by
  have g := trim_run a h
  by_cases e : t<8
  · rw [g.1 _ (by unfold center;omega)]
    exact (by decide +kernel : ∀u : Fin 8,
      bit (angle u.val+(4-center u.val))=sample u.val) ⟨t,e⟩
  have p : ∀u : Fin 13,8≤u.val → ∀v : Fin 32,(trim u.val).testBit v.val=true →
      v.val.testBit (u.val/2-4)=sample u.val := by decide +kernel
  have b := p ⟨t,by omega⟩ (by dsimp;omega) ⟨word _ _ 5,short ..⟩ g.2
  dsimp only at b
  rw [word_bit _ _ (by omega),show center t+↑(t/2-4:Nat)=4 by unfold center;omega] at b
  exact b

theorem Incoming.alarm (a : Incoming z) : Queue.Flare.first z 16 :=
  Wave.signal a (by decide)

theorem Incoming.zero (a : Incoming z) :
    step z 8=false ∧ Queue.Flare.first (step z) 15 := by
  refine ⟨a.read,?_,fun t h => ?_⟩
  · have u := a.alarm.1
    rw [show 16=1+15 by decide,run_add] at u
    exact u
  change ¬Queue.Flare.lit (run (run z 1) t)
  rw [←run_add]
  exact a.alarm.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

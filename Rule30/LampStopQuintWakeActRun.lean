import Rule30.LampStopQuintWakeActCheck
import Rule30.LampStopQuintWakeSignal

/-!
Two independent literal pins and an opcode. After a transient the
unmodified orbit retains the first input and the computed answer in
a moving pair. Both bits reach the listener at an unbounded distance.
-/
namespace Rule30.LampStop.Quint.Wake.Act
open Grid.Revisit.ClockRail
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

variable {x : Row} {j : Int} {g : Op} {b c : Bool} {m t : Nat}

theorem fire (h : Patch x j 252 (data g b c)) :
    Pair (run x 1440) (j-480) b (eval g b c) := by
  have u := h.travel (table g b c)
  rw [show 90*16=1440 by rfl,show (30:Int)*↑(16:Nat)=480 by rfl] at u
  exact u

def distance (m : Nat) : Int := 60*↑m
def load (m : Nat) (g : Op) (b c : Bool) : Row := fun r =>
  if distance m≤r ∧ r<distance m+252 then
    (data g b c).testBit (r-distance m).toNat
  else stock 0 r

theorem installed (m : Nat) (g : Op) (b c : Bool) :
    Patch (load m g b c) (distance m) 252 (data g b c) := by
  constructor
  · intro k i l
    rw [load,if_neg (by omega),←stock_shift m]
    unfold stock distance
    congr 1; omega
  intro k l
  rw [load,if_pos (by omega),show (distance m+↑k-distance m).toNat=k by omega]

theorem literals (m : Nat) (g : Op) (b c : Bool) :
    let x := load m g b c
    x (distance m+9)=b ∧ x (distance m+20)=c ∧
    ∀r, r≠distance m+9 → r≠distance m+20 → x r=load m g false false r := by
  have a := installed m g b c
  refine ⟨(a.2 9 (by decide)).trans (pins g b c).1,
    (a.2 20 (by decide)).trans (pins g b c).2,?_⟩
  intro r l q
  unfold load
  split
  · rw [rest _ _ _ _ (by omega) (by omega),rest _ _ _ _ (by omega) (by omega)]
  rfl

theorem approaching (l : 24≤m) :
    Pair (run (load m g b c) 1440) (60*↑(m-8:Nat)) b (eval g b c) := by
  have u := fire (installed m g b c)
  rw [show distance m-480=60*↑(m-8:Nat) by unfold distance;omega] at u
  exact u

theorem quiet (l : 24≤m) (a : t<180*m+6) :
    run (load m g b c) t 0=Beat.normal t := by
  by_cases u : t<1440
  · have r : ∀z<distance m, load m g b c z=stock 0 z := by
      intro z e
      rw [load,if_neg (by omega)]
    rw [sameWest _ r t 0 (by unfold distance;omega),silentBeat]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1440≤t by omega)
  rw [run_add,(approaching l).quiet (by omega),Beat.normal,Beat.normal,
    show (1440+v)%12=v%12 by omega]

theorem entered (l : 24≤m) :
    Pair (run (load m g b c) (180*m)) 0 b (eval g b c) := by
  rw [show 180*m=1440+180*(m-8) by omega,run_add]
  exact (approaching l).arrival

theorem first (m : Nat) (l : 24≤m) (g : Op) (b c : Bool) :
    let x := load m g b c
    Beat.sees x (180*m+4) ∧ (∀t<180*m+4,¬Beat.sees x t) ∧
    run x (180*m+4) 4=b ∧ run x (180*m+4) 69=eval g b c := by
  let x := load m g b c
  have h : Pair (run x (180*m)) 0 b (eval g b c) := entered l
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Beat.sees,Beat.hit]
    rw [quiet l (by omega),quiet l (by omega),show 180*m+4+2=180*m+6 by omega,
      run_add,h.now.2.1,Beat.normal,Beat.normal,show (180*m+4)%12=4 by omega,
      show (180*m+4+1)%12=5 by omega]
    decide
  · intro t a
    simp only [Beat.sees,Beat.hit]
    rw [quiet l (by omega),quiet l (by omega),quiet l (by omega)]
    exact Beat.silent t
  · rw [run_add]
    exact h.now.2.2
  rw [show 180*m+4=1440+(180*(m-8)+4) by omega,run_add]
  exact (approaching l).low

end Rule30.LampStop.Quint.Wake.Act

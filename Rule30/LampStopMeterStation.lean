import Rule30.LampStopMeterFirst

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

/-!
Locate the observer at physical site zero before launching a finite
script. The translation depends only on instruction sizes. Its left
exterior is one fixed periodic stock at the same absolute phase for
all scripts, operands and answers.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def stand (p : Script) := cut p+20*(finishTime p+1)
def loaded (p : Script) (c : Bool) : Row := fun j => row (seed p c) (j-↑(stand p))
def setback (p : Script) := (finishTime p)/4+5*(cost p+finishTime p+1)
def stamp (p : Script) (r : Registers) := finishTime p+due (setback p) r.pulses r.data

theorem ticks (p : Script) : finishTime p%12=0 := by
  have k : cost p%12=0 := by
    induction p with
    | nil => rfl
    | cons a p ih => cases a <;> simp only [cost,Op.ticks] <;> omega
  unfold finishTime
  omega

theorem layout (p : Script) :
    finishRay p+4*setback p=stand p+finishTime p ∧ 3≤setback p := by
  have e := ticks p
  unfold stand setback cut finishRay
  omega

theorem date (p : Script) (r : Registers) :
    stamp p r=12+30*(finishTime p/12+cost p+finishTime p+1+r.pulses)+10*r.data.toNat := by
  have e := ticks p
  unfold stamp due setback
  omega

theorem exteriors (p : Script) (c : Bool) (j : Int) :
    (j≤20*(↑(finishTime p)+1) → loaded p c j=wallpaper j) ∧
    (↑(stand p)<j → loaded p c j=false) := by
  constructor
  · intro e
    have d := commonStock p c
    have g : j≤↑(stand p) := by unfold stand;omega
    rw [loaded,RingScan.row,if_neg (by omega),show (-(j-↑(stand p))).toNat=
      cut p+(20*(↑(finishTime p)+1)-j).toNat by unfold stand;omega]
    change drop (seed p c) (cut p) _=_
    rw [d,wallpaper]
    have cert : ∀i : Fin 20,(Ripple.code true false).testBit i=picture i 0 := by
      decide +kernel
    change (Ripple.code true false).testBit (_%20)=_
    rw [show (20*(↑(finishTime p)+1)-j).toNat%20=(-j%20).toNat by omega]
    exact cert ⟨(-j%20).toNat,by omega⟩
  · intro h
    rw [loaded,RingScan.row,if_pos (by omega)]

theorem station (p : Script) (c : Bool) (t : Nat) :
    Rule30.run (loaded p c) t 0=steps (seed p c) t (stand p+t) := by
  have transport (j : Int) : Rule30.run (loaded p c) t j=
      Rule30.run (row (seed p c)) t (j-↑(stand p)) := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
        show j-1-↑(stand p)=j-↑(stand p)-1 by omega,
        show j+1-↑(stand p)=j-↑(stand p)+1 by omega]
  rw [transport,←ordinary,sample,show (0:Int)-↑(stand p)=↑t-↑(stand p+t:Nat) by omega]

theorem response (p : Script) (c : Bool) (l : valid p ⟨c,0⟩)
    (t : Nat) (a : t≤stamp p (evaluate p ⟨c,0⟩)) :
    Rule30.run (loaded p c) t 0=(beat 0 t ^^ decide (t=stamp p (evaluate p ⟨c,0⟩))) := by
  rw [station]
  by_cases b : t<finishTime p
  · have g := cone (commonStock p c) (20*(finishTime p+1)) t (by omega)
    have h : t≠stamp p (evaluate p ⟨c,0⟩) := by unfold stamp;omega
    rw [stand,g,decide_eq_false h,Bool.xor_false,
      show 20*(finishTime p+1)=4*(5*(finishTime p+1)) by omega,phase,beat,beat,
      show (t+24*(5*(finishTime p+1)))%30=(t+24*0)%30 by omega]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show finishTime p≤t by omega)
  obtain ⟨h,d⟩ := finish p c l
  have s : State (steps (seed p c) (finishTime p)) (finishRay p)
      (evaluate p ⟨c,0⟩).pulses (evaluate p ⟨c,0⟩).data :=
    ⟨h.pulses,truncate h.mark (short _),d⟩
  have f := ticks p
  rw [steps_add,←Nat.add_assoc,←(layout _).1,
    reached (by unfold finishRay;omega) s _ _ (layout _).2 (by unfold stamp at a;omega),
    answer,beat,beat,show (u+24*setback p)%30=(finishTime p+u+24*0)%30 by
      unfold setback;omega]
  simp [stamp]

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

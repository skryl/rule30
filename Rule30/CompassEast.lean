import Rule30.CompassEdge

/-!
Changing stock bits at −7, −6 and −5 launches a rightward
signal in both cases. Their phases depend on the old count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Relay
open Ruler

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

dispatchCutCertificate eastZero 102986347869562527320968379433 3674012466354288083065908468455493005 6 11 67874500368965083586 95 61 80 61 0 1 0 60 16400
dispatchCutCertificate eastFull 289768536687198379435685528899847315059045 835373718099228445468249 0 1 0 140 40 80 40 0 1 0 60 16

def src (b : Bool) := if b then Form.bare else Form.left
def width (b : Bool) := if b then 41 else 70
def time (b : Bool) := if b then 40 else 61
def out (b : Bool) := if b then 91 else 15
def init (b : Bool) := if b then eastFull_word else eastZero_word
def drive (b : Bool) := if b then eastFull_drive else eastZero_drive

def patch (j : Int) := stock 0 j ^^ decide (-7≤j ∧ j≤ -5)
def loadRow (x : Row) : Row := fun j => if j<0 then patch j else x j

private theorem route (b : Bool) : Route (src b).group Form.right.group
    (width b+(src b).span) (out b) (init b) (drive b) (time b) := by
  cases b
  · exact eastZero
  · exact eastFull

private theorem first (b : Bool) (i : Fin (width b)) :
    (init b).testBit i.val=patch (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem leads (b : Bool) (t : Fin (time b)) (i : Fin 2) :
    (drive b).testBit (2*t.val+i.val)=stock t.val (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem positions (b : Bool) :
    7<width b ∧ LowEq (init b >>> width b) (src b).word (src b).span ∧
    5≤out b ∧ LowEq (evolve (init b) (time b)) 17 5 ∧
    Aligned .right (time b) (-↑(width b)) := by
  cases b <;> unfold Aligned <;> decide +kernel

variable {x : Row} {c : Nat} {b : Bool}

theorem Record.entry (h : Compass.Record c x) (e : decide (c≠0)=b) :
    Head (src b) (loadRow x) 0 := by
  by_cases z : c=0
  · subst c
    have a := (h.copy (x:=loadRow x) (fun _ hi => if_neg (by omega))).2
    rw [←e]
    exact a
  have u := (h.restart z).2.1
  rw [←e,decide_eq_true z]
  refine ⟨fun i hi => ?_,u.2⟩
  rw [loadRow,if_neg (by omega)]
  have q := u.1 i hi
  rwa [Compass.full,if_neg (by omega)] at q

theorem install (a : Head (src b) (loadRow x) 0) :
    Mark (src b).group (width b+(src b).span) (init b) (loadRow x) (-↑(width b)) := by
  refine ⟨fun i hi => ?_,?_⟩
  · by_cases e : i<width b
    · rw [loadRow,if_pos (by omega)]
      exact (first b ⟨i,e⟩).symm
    have h := a.1 (i-width b) (by omega)
    rw [show (0:Int)+↑(i-width b:Nat)= -↑(width b)+i by omega,
      ← (positions b).2.1.read _ (by omega),Nat.testBit_shiftRight,
      show width b+(i-width b)=i by omega] at h
    exact h
  rw [show -↑(width b)+↑(width b+(src b).span:Nat)=(0:Int)+(src b).span by omega]
  exact a.2

theorem launch (a : Head (src b) (loadRow x) 0) :
    Lane .right (frame (loadRow x) (time b)) (time b) (-↑(width b)) ∧
    Clean (loadRow x) 0 (time b) (-↑(width b)) := by
  obtain ⟨last,trace⟩ := route b _ _ (install a)
  have pos := positions b
  have edge (t : Nat) (lt : t<time b) (i : Nat) (lo : i<2) :
      frame (loadRow x) t (-↑(width b)+i)=stock t (-↑(width b)+i) := by
    rw [trace _ lt _ lo,Nat.testBit_shiftRight]
    exact leads b ⟨t,lt⟩ ⟨i,lo⟩
  have lower (t : Nat) (le : t≤time b) (j : Int) (lo : j< -↑(width b)) :
      frame (loadRow x) t j=stock t j := by
    induction t generalizing j with
    | zero =>
      rw [origin,loadRow,if_pos (by omega),patch,
        decide_eq_false (by omega),Bool.xor_false]
    | succ t ih =>
      have prev (k : Int) (hk : k< -↑(width b)+2) :
          frame (loadRow x) t k=stock t k := by
        by_cases low : k< -↑(width b)
        · exact ih (by omega) _ low
        have d := edge t (by omega) (k+width b).toNat (by omega)
        rwa [show -↑(width b)+↑(k+width b).toNat=k by omega] at d
      rw [add,tick,prev _ (by omega),prev _ (by omega),prev _ (by omega),stock.next]
  constructor
  · refine ⟨pos.2.2.2.2,⟨fun i hi => ?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,fun j lo => ?_⟩
    · change i<5 at hi
      exact (last.1 _ (Nat.lt_of_lt_of_le hi pos.2.2.1)).trans (pos.2.2.2.1.read _ hi)
    simp [lower _ (Nat.le_refl _) j lo]
  intro t lt j lo
  rw [Nat.zero_add]
  by_cases low : j< -↑(width b)
  · exact lower _ (by omega) j low
  have d := edge t lt (j+width b).toNat (by omega)
  rwa [show -↑(width b)+↑(j+width b).toNat=j by omega] at d

end Rule30.Rotor.Front.Pair.Compass.Port.Relay

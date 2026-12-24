import Rule30.BobbinLogicTailPrimeEpochSwitchLanding
import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerPair

/-! A fresh control advances through one two-bit instruction per tick.
Both choices of the original source receive the same operands, and with
every selector low all successive writes belong to the same causal path. -/

namespace Rule30.WriteChain

set_option maxHeartbeats 4000000

def Commands (w : Wave) (r s n : Nat) (x y : Nat → Bool) :=
  ∀c i, i<n →
    w c (s+i) (r+2*i+1)=x i ∧ w c (s+i) (r+2*i+2)=(y i ^^ x i)

def result (start : Bool) (x y : Nat → Bool) : Nat → Bool
  | 0 => start
  | i+1 => Marker.gate (result start x y i) (x i) (y i)

variable {w : Wave} {pin bound r s n : Nat} {events : List Event} {x y : Nat → Bool}

theorem Commands.step (a : Commands w r s n x y) (h : Follows w) (c : Bool)
    (i : Nat) (l : i<n) :
    w c (s+(i+1)) (r+2*(i+1)) = Marker.gate (w c (s+i) (r+2*i)) (x i) (y i) := by
  rw [←Nat.add_assoc,show r+2*(i+1)=r+2*i+2 by omega,h,localRule,
    (a c i l).1,(a c i l).2]
  exact (show ∀u v b : Bool,(b ^^ v ^^ (v || u))=Marker.gate u v b by decide) _ _ _

theorem Commands.compute (a : Commands w r s n x y) (h : Follows w) (c : Bool)
    (i : Nat) (l : i≤n) :
    w c (s+i) (r+2*i)=result (w c s r) x y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [a.step h c i (by omega),result,ih (by omega)]

theorem Commands.path (a : Commands w r s n x y) (h : Follows w)
    (p : Path w pin events ⟨r,s⟩) (i : Nat) (l : i≤n) (active : ∀j, j<i → x j=false) :
    ∃es, es.length=events.length+i ∧ Path w pin es ⟨r+2*i,s+i⟩ := by
  induction i with
  | zero => exact ⟨events,rfl,p⟩
  | succ i ih =>
    obtain ⟨es,len,path⟩ := ih (by omega) (fun _ q => active _ (by omega))
    let e : Event := ⟨r+2*i,s+i⟩
    have link : Link w e (r+2*i+2) (s+i) := by
      have g : Diff w (s+i) (r+2*i) := path.written
      refine ⟨⟨by unfold e;dsimp;omega,by exact Nat.le_refl _⟩,
        ⟨Nat.le_refl _,?_⟩,?_,?_⟩
      · intro u lo hi
        rw [show u=s+i by change s+i≤u at lo;omega]
        exact g
      · exact (a false i (by omega)).2.trans (a true i (by omega)).2.symm
      · intro c
        rw [h,localRule,(a c i (by omega)).1,active i (by omega),Bool.false_or]
    refine ⟨e::es,?_,?_⟩
    · rw [List.length_cons,len,Nat.add_assoc]
    rw [show r+2*(i+1)=r+2*i+2 by omega,←Nat.add_assoc]
    exact .write path link

end Rule30.WriteChain

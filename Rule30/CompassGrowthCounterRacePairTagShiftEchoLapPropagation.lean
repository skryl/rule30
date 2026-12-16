import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapContacts

/-!
One in-flight flip changes the chosen bit on every subsequent
lap. On every lap all earlier samples from its station are
unchanged. This includes every earlier gate in that burst.
The intervention is diagnostic and no edits occur in the
ordinary trajectories.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap

def edit (n m c : Nat) (b : Bool) (v : Stream) (j d : Nat) :=
  Cut.edit n (m+1) c b v j d

def crossingAt (c k e : Nat) := delay c*k+e

variable {n m c t i j d e k : Nat} {b : Bool} {v : Stream}

theorem previous (n m c : Nat) (b : Bool) (v : Stream) (j d k : Nat)
    (l : t<time c j k) :
    edit n m c b v j d t (site n m c k)=run (row n m c b v) t (site n m c k) := by
  unfold time at l
  exact Cut.prior n (m+1) c b v j d k (t:=t)
    (show t≤11*group c j k by omega)

theorem intervened (a : prepared n m c b v) (l : j≤m) (k d : Nat) :
    contact (edit n m c b v j d) n m c j k=if d≤delay c*k then !v j else v j := by
  have q := raw a l k
  have f := returned a l k
  rw [contact,time_eq] at q
  rw [time_eq] at f
  rw [contact,edit,Cut.edit,Payload.Cut.broken,Guard.splice,time_eq]
  by_cases p : d≤delay c*k
  · rw [if_neg (by omega),if_pos p,show delay c*k+(22*j+1)-(22*j+1+d)=delay c*k-d by omega]
    have h := Payload.causal_at (X:=Payload.port n (m+1)) (t:=22*j+1) (D:=delay c*k)
      (z:=row n m c b v) f p
    dsimp only at h
    rw [←f,q] at h
    exact (by decide : ∀x y : Bool,x≠y → x=(!y)) _ _ h.2
  rw [if_pos (by omega),if_neg p]
  exact q

theorem before_bit (a : prepared n m c b v) (l : i<j) (p : j≤m) (k d : Nat) :
    contact (edit n m c b v j d) n m c i k=v i := by
  rw [contact,previous _ _ _ _ _ _ _ _ (by rw [time_eq,time_eq];omega)]
  exact raw a (by omega) k

theorem single_flip (a : prepared n m c true v) (l : j≤m) (k : Nat)
    (s : 0<e) (u : e≤delay c) :
    let z := row n m c true v
    let r := edit n m c true v j (crossingAt c k e)
    r (time c j k+e)=Payload.flip (run z (time c j k+e)) (site n m c k+↑e) ∧
      (∀p≤k,contact r n m c j p=v j) ∧
      (∀p>k,contact r n m c j p=(!v j)) ∧
      (∀p,∀i<j,contact r n m c i p=v i) := by
  dsimp only
  refine ⟨?_,?_,?_,fun p _ h => before_bit a h l p _⟩
  · rw [edit,Cut.edit,Payload.Cut.broken,Guard.splice,time_eq,crossingAt,
      if_neg (by omega),show delay c*k+(22*j+1)+e-(22*j+1+(delay c*k+e))=0 by omega,run,
      site,station,row,show 22*j+1+(delay c*k+e)=delay c*k+(22*j+1)+e by omega]
    rw [Int.natCast_add,Int.add_assoc]
  · intro p h
    have q := Nat.mul_le_mul_left (delay c) h
    rw [intervened a l,crossingAt,if_neg (by omega)]
  intro p h
  have q := Nat.mul_le_mul_left (delay c) h
  rw [Nat.mul_succ] at q
  rw [intervened a l,crossingAt,if_pos (by omega)]

theorem at_contact (a : prepared n m c true v) (l : j≤m) (k : Nat) :
    let r := edit n m c true v j (delay c*k)
    (∀p<k,contact r n m c j p=v j) ∧ (∀p≥k,contact r n m c j p=(!v j)) := by
  dsimp only
  have q := a.1
  have h : 0<delay c := by unfold room at q;unfold delay;omega
  constructor
  · intro p e
    rw [intervened a l,if_neg (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left e h))]
  intro p e
  rw [intervened a l,if_pos (Nat.mul_le_mul_left _ e)]

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

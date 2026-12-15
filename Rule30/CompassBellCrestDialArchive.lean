import Rule30.CompassBellCrestDialCone

/-!
One continuation bit per archived bit gives a self-delimiting
read. Partial archives ask for a wider observation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Scope (Match)

def atLength (x : Row) (R n : Nat) : Bool :=
  decide (stop n≤R ∧ x (15+2*↑n)=false)

def archive (x : Row) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => x (14+2*↑i.val)

def retrieve (x : Row) (R : Nat) : Option Word :=
  ((List.range (R+1)).find? (atLength x R)).map (archive x)

variable {u : Stream} {w : Word} {x : Row} {R i : Nat}

theorem bit (h : i<w.length) : board u w (14+2*↑i)=w[i] := by
  rw [agrees _ _ _ (by unfold stop;omega),raw,
    if_neg (by omega),if_pos (by omega),if_neg (by omega),
    show (14+2*↑i-(14:Int)).toNat/2=i by omega,List.getElem?_eq_getElem h]
  rfl

theorem flagged (h : i<w.length) : board u w (15+2*↑i)=true := by
  rw [agrees _ _ _ (by unfold stop;omega),raw,if_neg (by omega),
    if_pos (by omega),if_pos (by omega)]

theorem finalBit (u : Stream) (w : Word) :
    board u w (15+2*↑w.length)=false := by
  rw [agrees _ _ _ (by unfold stop;omega),raw,if_neg (by omega),if_neg (by omega)]

theorem copied (m : Match x (board u w) R) (l : stop w.length≤R) :
    archive x w.length=w := by
  apply List.ext_getElem (by simp [archive])
  intro i _ h
  simp only [archive,List.getElem_ofFn]
  rw [m _ (by omega) (by unfold stop at l;omega),bit h]

theorem retrieved (m : Match x (board u w) R) :
    retrieve x R=if stop w.length≤R then some w else none := by
  have q (i : Nat) (e : i<w.length) : (!atLength x R i)=true := by
    rw [Bool.not_eq_true',atLength,decide_eq_false_iff_not]
    rintro ⟨l,a⟩
    unfold stop at l
    rw [m _ (by omega) (by omega),flagged e] at a;contradiction
  rw [retrieve]
  split
  · rename_i l
    have h : (List.range (R+1)).find? (atLength x R)=some w.length := by
      rw [List.find?_range_eq_some,atLength,decide_eq_true_eq,List.mem_range]
      refine ⟨⟨l,?_⟩,by unfold stop at l;omega,q⟩
      rw [m _ (by omega) (by unfold stop at l;omega),finalBit]
    rw [h]
    exact congrArg some (copied m l)
  rename_i l
  have h : (List.range (R+1)).find? (atLength x R)=none := by
    rw [List.find?_range_eq_none]
    intro i _
    by_cases e : i<w.length
    · exact q i e
    rw [Bool.not_eq_true',atLength,decide_eq_false_iff_not]
    unfold stop at *
    omega
  rw [h];rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial

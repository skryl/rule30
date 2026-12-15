import Rule30.DoubleRelayAdmissionPhysical

/-!
The first two digits are both admitted before any older digit.
Four passes expose a, a XOR d, a, b for each older digit d.
This gives all eight triples on a common set of observations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
open Serial (writeTime returnTime symbol)

def cross (d : Word) (k j u : Nat) := index d k (entry j+u)
def older (d : Word) (k j : Nat) (x : Row) :=
  raw x (cross d k j 0) ^^ raw x (cross d k j 1)

theorem selected (d : Word) (z : Bits) (k : Nat) :
    result d z (index d k 0)=pack (spin z k) ∧
      result d z (index d k 1)=pack (swap (spin z k)) := by
  rw [atTime _ _ _ _ (positive d),atTime _ _ _ _ (by unfold turns;omega)]
  exact ⟨rfl,rfl⟩

theorem controls (d : Word) (z : Bits) (k : Nat) :
    raw (input d z) (index d k 0)=(spin z k).1 ∧
      raw (input d z) (index d k 1)=(spin z k).2 := by
  rw [(read d z _).1,(read d z _).1,(selected _ _ _).1,(selected _ _ _).2,high,high];exact ⟨rfl,rfl⟩

theorem crossed (d : Word) (z : Bits) (k j : Nat) (l : j<d.length) :
    let x := input d z
    let y := spin z k
    let c := bit (old d k) j
    raw x (cross d k j 0)=y.1 ∧
      raw x (cross d k j 1)=(y.1 ^^ c) ∧
      raw x (cross d k j 2)=y.1 ∧
      raw x (cross d k j 3)=y.2 ∧
      older d k j x=c := by
  have e (u : Nat) (v : u≤4) :
      raw (input d z) (cross d k j u)=symbol (crossing (bit (old d k) j) (spin z k) u) := by
    rw [(read d z _).1,cross,atCross _ _ _ _ _ l v]
  dsimp only [older]
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  simp [crossing,high,swap,invert]

theorem preserved (d : Word) (z : Bits) (k j : Nat) (l : j≤d.length) :
    (here d z k (j+2)).tape=(old d k).drop j++(true::waiting (spin z k)) :=
  delayed _ _ _ (by rwa [old_length])

theorem stored (d : Word) (z : Bits) (k j : Nat) (l : j<d.length) :
    let x := input d z
    (here d z k (j+2)).tape=(old d k).drop j++
      (true::waiting (raw x (cross d k j 2),raw x (cross d k j 3))) := by
  obtain ⟨_,_,e,u,_⟩ := crossed d z k j l
  dsimp only
  rw [e,u]
  exact preserved _ _ _ _ (by omega)

def sourceRead (d : Word) (x : Row) (k p : Nat) : Bool :=
  if p<2 then raw x (index d k p) else
  if p<d.length+2 then older d k (p-2) x else
  if p=d.length+2 then decide (Pent.read (run x (returnTime (index d k (entry d.length))))≠0)
  else decide (Pent.read (run x (returnTime (marker d k (p-(d.length+3)))))=0)

theorem heads (d : Word) (z : Bits) (k p : Nat) (l : p<phases d.length) :
    (here d z k p).tape.head?=some (sourceRead d (input d z) k p) := by
  match p with
  | 0 =>
    rw [sourceRead,if_pos (by decide),(controls _ _ _).1];rfl
  | 1 =>
    rw [sourceRead,if_pos (by decide),(controls _ _ _).2];rfl
  | j+2 =>
    rw [sourceRead,if_neg (by omega)]
    by_cases u : j<d.length
    · have v : j<(old d k).length := by rwa [old_length]
      rw [if_pos (by omega),preserved _ _ _ _ (by omega),show j+2-2=j by omega,
        (crossed _ _ _ _ u).2.2.2.2,bit,List.getElem?_eq_getElem v,List.drop_eq_getElem_cons v]
      rfl
    rw [if_neg (by omega)]
    by_cases e : j=d.length
    · subst j
      have a := atEntry (old d k) (spin z k) d.length (by rw [old_length];omega)
      rw [if_pos rfl,preserved _ _ _ _ (by omega),
        List.drop_eq_nil_of_le (by rw [old_length];omega),(read d z _).2.1,
        atTime _ _ _ _ (by unfold entry turns;omega),a,decide_eq_true (nonzero _)]
      rfl
    let i := j-(d.length+1)
    have a : i<6 := by unfold i;unfold phases at l;omega
    have f : (here d z k (j+2)).tape=body d.length (spin z k) i := by
      change queue (old d k) (spin z k) (j+2)=_
      rw [show j+2=(old d k).length+3+i by rw [old_length];unfold i;omega,bodyAt,old_length]
    rw [if_neg (by omega),f,(arm _ _ _ a).2,show j+2-(d.length+3)=i by unfold i;omega,
      (read d z _).2.1,atMarker _ _ _ _ a]
    simp [pulse]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

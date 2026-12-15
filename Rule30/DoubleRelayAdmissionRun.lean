import Rule30.DoubleRelayAdmissionTable

/-!
A fixed sequence of tables uses the original digits once. The
following cycle repeats independently of all admission choices.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

def index (d : Word) (k i : Nat) := turns d.length*k+i
def command (d : Word) (n : Nat) :=
  instruction (old d (n/turns d.length)) (n%turns d.length)
def result (d : Word) (z : Bits) (n : Nat) :=
  code (old d (n/turns d.length)) (spin z (n/turns d.length)) (n%turns d.length)
def marker (d : Word) (k i : Nat) := index d k (begin d.length+i)

theorem positive (d : Word) : 0<turns d.length := by unfold turns;omega

theorem clock (d : Word) (k i : Nat) (l : i<turns d.length) :
    index d k i/turns d.length=k ∧ index d k i%turns d.length=i := by
  rw [index,Nat.mul_add_div (positive d),Nat.div_eq_of_lt l,Nat.add_comm (turns d.length*k),
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem atTime (d : Word) (z : Bits) (k i : Nat) (l : i<turns d.length) :
    result d z (index d k i)=code (old d k) (spin z k) i := by
  rw [result,(clock d k i l).1,(clock d k i l).2]

theorem firstCode (d : Word) (z : Bits) : result d z 0=pack z := by
  simp [result,Nat.zero_mod,spin,code]

theorem recurrence (d : Word) (z : Bits) (n : Nat) :
    command d n (result d z n)=result d z (n+1) := by
  let k := n/turns d.length
  let i := n%turns d.length
  have a : i<turns d.length := Nat.mod_lt _ (positive d)
  have e : n=index d k i := (Nat.div_add_mod n (turns d.length)).symm
  have u : i<turns (old d k).length := by rwa [old_length]
  rw [e,command,(clock d k i a).1,(clock d k i a).2,atTime _ _ _ _ a,progress _ _ _ u]
  by_cases v : i+1<turns d.length
  · rw [show index d k i+1=index d k (i+1) by unfold index;omega,atTime _ _ _ _ v]
  rw [show index d k i+1=index d (k+1) 0 by unfold index;rw [Nat.mul_succ];omega,
    atTime _ _ _ _ (positive d),show i+1=turns (old d k).length by rw [old_length];omega,endAt,spin]
  rfl

theorem fixed (d : Word) (n : Nat) (u : turns d.length≤n) :
    command d (n+turns d.length)=command d n := by
  have e := Nat.div_pos u (positive d)
  have h := Nat.div_pos (show turns d.length≤n+turns d.length by omega) (positive d)
  simp [command,old,show n/turns d.length≠0 by omega,
    show (n+turns d.length)/turns d.length≠0 by omega]

theorem atMarker (d : Word) (z : Bits) (k i : Nat) (l : i<6) :
    result d z (marker d k i)=emit i (spin z k) := by
  rw [marker,atTime _ _ _ _ (by unfold turns begin;omega)]
  have h := emitAt (old d k) (spin z k) i l
  rwa [old_length] at h

theorem atCross (d : Word) (z : Bits) (k j u : Nat) (l : j<d.length) (h : u≤4) :
    result d z (index d k (entry j+u))=crossing (bit (old d k) j) (spin z k) u := by
  rw [atTime _ _ _ _ (by unfold turns entry;omega)]
  exact across _ _ _ _ (by rwa [old_length]) h

theorem isZero (d : Word) (z : Bits) (n : Nat) (l : n<turns d.length) :
    code d z n=0 ↔ ∃ i<6,n=begin d.length+i ∧ z=target i := by
  constructor
  · by_cases e : n≤entry d.length
    · simp only [code,if_pos e,crossing]
      repeat' first | split | exact fun h => absurd h (nonzero _)
    let i := n-begin d.length
    have u : i<6 := by unfold i begin;unfold turns at l;omega
    have h : n=begin d.length+i := by unfold i begin;unfold entry at e;omega
    rw [h,emitAt _ _ _ u,pulse]
    exact fun e => ⟨i,u,rfl,e⟩
  rintro ⟨i,v,rfl,e⟩
  rw [emitAt _ _ _ v,pulse];exact e

theorem occurrence (d : Word) (z : Bits) (n : Nat) :
    result d z n=0 ↔ ∃ k i,i<6 ∧ n=marker d k i ∧ spin z k=target i := by
  constructor
  · intro g
    let k := n/turns d.length
    let p := n%turns d.length
    have a : p<turns (old d k).length := by rw [old_length];exact Nat.mod_lt _ (positive d)
    obtain ⟨i,l,v,h⟩ := (isZero (old d k) (spin z k) p a).mp g
    rw [old_length] at v
    exact ⟨k,i,l,by unfold marker index;rw [←v];exact (Nat.div_add_mod n _).symm,h⟩
  rintro ⟨k,i,l,rfl,h⟩
  rw [atMarker _ _ _ _ l,pulse];exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

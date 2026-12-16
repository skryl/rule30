import Rule30.PentaTollSwiftPipe
import Rule30.PentaTollEyeOrder

/-! Verify the full order law from the raw channel specification.
At the cut after tap k there are exactly |w| input periods and
three additional slots per tap, including the unused slots. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
open Eye (record merge)
set_option Elab.async false
variable {α : Type} {c : Code α} {w : List α} {incoming outgoing : Nat → Bool}

theorem blank (a : Nat → α) (v : Nat → Bool) (j n : Nat)
    (e : ∀i,i<n → v (j+i)=false) : record a v j n=[] := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h := e 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h
    rw [record,Pitch.slide,Eye.names,h,if_neg (by decide)]
    apply ih
    intro i l
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact e _ (by omega)

theorem once (a : Nat → α) (v : Nat → Bool) (j n k : Nat) (l : k<n)
    (e : ∀i,i<n → (v (j+i)=true ↔ i=k)) : record a v j n=[a (j+k)] := by
  have b := blank a v j k (by
    intro i r
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,e _ (by omega)]
    omega)
  have d := blank a v (j+k+1) (n-(k+1)) (by
    intro i r
    apply Bool.eq_false_iff.mpr
    rw [show j+k+1+i=j+(k+1+i) by omega,ne_eq,e _ (by omega)]
    omega)
  rw [show n=k+(1+(n-(k+1))) by omega,merge,b,List.nil_append,merge,d,List.append_nil,
    record,Pitch.slide,Eye.names,(e _ l).mpr rfl]
  rfl

theorem Pipe.initialWord (p : c.Pipe w incoming outgoing) (i : Nat) (l : i≤w.length) :
    record c.address incoming 0 (c.period*i)=w.take i := by
  induction i with
  | zero => rw [Nat.mul_zero];rfl
  | succ i ih =>
    have h : i<w.length := by omega
    have f := once c.address incoming (c.period*i) c.period (c.root w[i])
      (c.rootRange w[i]).2 (p.initial i h)
    rw [Nat.mul_succ,merge,Nat.zero_add,ih (by omega),f,(c.fromRoot w[i] i).2,
      List.take_succ_eq_append_getElem h]

theorem copiedChunk (k n : Nat)
    (copy : ∀t,t<3 → (incoming (c.period*n+3*k+t)=true ↔
      t=c.tritAt (k/3) ∧ outgoing k=true))
    (read : outgoing k=true → c.address (c.route n k)=c.target k) :
    record c.address incoming (c.period*n+3*k) 3=record c.target outgoing k 1 := by
  by_cases e : outgoing k=true
  · rw [once _ _ _ _ _ (c.tritBound (k/3)) (by
      intro i l
      rw [copy _ l,and_iff_left e]),←route,read e]
    rw [record,Pitch.slide,Eye.names,if_pos e];rfl
  rw [blank _ _ _ _ (by
    intro i l
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,copy _ l]
    exact fun h => e h.2)]
  rw [record,Pitch.slide,Eye.names,if_neg e];rfl

theorem Pipe.chunk (p : c.Pipe w incoming outgoing)
    (ne : w≠[]) (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (k : Nat) : record c.address incoming (c.period*w.length+3*k) 3=
      record c.target outgoing k 1 := by
  exact copiedChunk k _ (p.copy k) (p.read ne active k)

theorem Pipe.fifo (p : c.Pipe w incoming outgoing)
    (ne : w≠[]) (active : ∀k,outgoing k=true → incoming (k/3)=true)
    (k : Nat) : record c.address incoming 0 (c.period*w.length+3*k)=
      w++record c.target outgoing 0 k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,p.initialWord _ (Nat.le_refl _),
      List.take_of_length_le (Nat.le_refl _)]
    exact (List.append_nil w).symm
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,merge,Nat.zero_add,ih,p.chunk ne active,
      List.append_assoc,merge c.target _ 0 k 1,Nat.zero_add]

end Rule30.Penta.Toll.Swift.Nine.Code

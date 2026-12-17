import Rule30.TrackQuorumBankPilot

/-! A bounded one-bit detector with the new startup. The operational
definitions use arithmetic and local updates. No tap function or
stored polarity table is involved. -/
namespace Rule30.TrackQuorum.Bank
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def hit (p : CTS.Program) (f : Stream) (t : Nat) :=
  (List.range t).any (fun k =>
    let b := Clock.boot p k
    decide (b≤t) && first p f k && bell p (iterate p f b (t-b)))

def direct (p : CTS.Program) (f : Stream) (t : Nat) := hit p f t && marker p f t

def detect (p : CTS.Program) (a : List Bool) :=
  if a.isEmpty then false else direct p (fun i => a[i]?.getD false) (a.length-1)

variable {p : CTS.Program} {f g : Stream} {t k : Nat}

theorem equalTest (p : CTS.Program) (h : ∀u,u≤date p k → f u=g u) :
    test p f k=test p g k := by
  have l : ∀u,u<date p k → f u=g u := fun i a => h i (by omega)
  simp only [test,estimate,stored p h,full,previous p still l,h _ (Nat.le_refl _)]

theorem equalFirst (p : CTS.Program) (h : ∀u,u≤date p k → f u=g u) :
    first p f k=first p g k := by
  have r : ∀j,j<k → test p f j=test p g j := by
    intro j l
    have a : date p j≤date p k :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    exact equalTest p (fun i b => h i (by omega))
  rw [first,first,equalTest p h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range]
  exact forall_congr' fun j => forall_congr' fun l => by rw [r j l]

theorem preserve (p : CTS.Program) (h : ∀u,u≤t → f u=g u)
    (a : hit p f t=true) : hit p g t=true := by
  simp only [hit,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at a ⊢
  obtain ⟨j,b,⟨l,q⟩,r⟩ := a
  have c := (schedule p j).2
  have d : date p j≤t := by omega
  have m := equalFirst p (k:=j) (f:=f) (g:=g) (fun i v => h i (by omega))
  have n := updated p (s:=Clock.boot p j) (n:=t-Clock.boot p j) (f:=f) (g:=g)
    (fun i v => h i (by omega))
  exact ⟨j,b,⟨l,m ▸ q⟩,n ▸ r⟩

theorem usable (p : CTS.Program) (h : ∀u,u≤t → f u=g u) :
    direct p f t=direct p g t := by
  have a : hit p f t=hit p g t :=
    Bool.eq_iff_iff.mpr ⟨preserve p h,preserve p (fun i l => (h i l).symm)⟩
  rw [direct,direct,a,markerPrefix p h]

theorem finiteInput (p : CTS.Program) (f : Stream) (t : Nat) :
    detect p (input f t)=direct p f t := by
  have l : (input f t).length=t+1 := List.length_ofFn
  rw [detect,if_neg (by intro e;rw [List.isEmpty_iff] at e;rw [e,List.length_nil] at l;omega),
    l,Nat.add_sub_cancel]
  apply usable
  intro i h
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some]
  simp only [input,List.getElem_ofFn]

theorem catches (a : ∀u,u<t → f u=g u) (b : f t≠g t)
    (h : detect p (input f t)=true) : detect p (input g t)=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  rw [finiteInput,direct,Bool.and_eq_true] at h q
  exact b (sensitive a (h.2.trans q.2.symm))

end Rule30.TrackQuorum.Bank

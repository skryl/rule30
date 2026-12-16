import Rule30.PentaNeedleStep

/-! The binary clock simulates every cyclic tag program. Only
ranks strictly below the final extent are required. -/
namespace Rule30.Penta.Needle
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {A : View} {w : Word} {p : CTS.Program} {k : Nat}

theorem dates (start : Loaded A w)
    (h : Counts A (k+(line p w k).length)) (live : ∀i<k,line p w i≠[]) :
    walk p A w.length k=book (A 0) k (line p w k) := by
  induction k with
  | zero => exact (first start).symm
  | succ k ih =>
    obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil (live k (by omega))
    have u := Veil.update p w k b v e
    have f : Counts A (k+(b::v).length+(Veil.issue p k b).length) := by
      rw [u,List.length_append] at h
      rwa [List.length_cons,show k+(v.length+1)+(Veil.issue p k b).length=
        k+1+(v.length+(Veil.issue p k b).length) by omega]
    rw [walk,ih (by rw [e];exact smaller f (Nat.le_add_right ..))
      (fun i l => live i (by omega)),e,u]
    exact next p f

theorem physical (start : Loaded A w)
    (h : Counts A (k+(line p w k).length)) (live : line p w k≠[]) :
    head A k (walk p A w.length k)=(line p w k).head?.getD false := by
  rw [dates start h (Veil.earlier_live p w k live)]
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil live
  rw [e] at h ⊢
  exact read h

theorem chronological (M : Key) (k : Nat) (b : Bool) (w v : Word) :
    let e := k+1+(w++v).length
    (book M k (b::w)).date<due k e ∧ due k e<(book M (k+1) (w++v)).date := by
  let e := k+1+(w++v).length
  let j := k+(b::w).length
  have a := (compact M k (b::w)).2
  have q : 0<2^k := Nat.two_pow_pos _
  have d : 0<2^e := Nat.two_pow_pos _
  have f : j≤e := by unfold j e;rw [List.length_cons,List.length_append];omega
  have h := Nat.mul_le_mul_left (2*k+1) (Nat.pow_le_pow_right (by decide : 0<2) f)
  change base k j+pack M k (b::w)<due k e ∧ due k e<base (k+1) e+pack M (k+1) (w++v)
  change pack M k (b::w)+2^k≤2^j at a
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul] at h
  rw [base,due,base,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  omega

theorem order (start : Loaded A w)
    (h : Counts A (k+1+(line p w (k+1)).length)) (live : line p w k≠[]) :
    let z := walk p A w.length k
    let y := walk p A w.length (k+1)
    z.date<due k y.extent ∧ due k y.extent<y.date := by
  have v : ∀i<k+1,line p w i≠[] := by
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|f
    · exact live
    exact Veil.earlier_live _ _ _ live i f
  obtain ⟨b,g,a⟩ := List.exists_cons_of_ne_nil live
  have e := Veil.update p w k b g a
  have lt : k+(line p w k).length≤k+1+(line p w (k+1)).length := by
    rw [a,e,List.length_cons,List.length_append];omega
  dsimp only
  rw [dates start h v,dates start (smaller h lt) (Veil.earlier_live _ _ _ live),e,a]
  exact chronological (A 0) k b g _

end Rule30.Penta.Needle

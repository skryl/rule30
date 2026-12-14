import Rule30.TwinControl

/-! Initial encoding of independent first-pass choices. -/
namespace Rule30.Twin
open RingScan RingScan.Carry

def load (p : Program) (h e : Tape) (n : Nat) (v : Bool) :=
  push (one p (early p h e) n v)

variable (p : Program) (h e : Tape) (v : Bool) {n k i : Nat}

theorem unchanged (a : width n+2≤i) :
    load p h e n v i=seed p n v i := by
  have eq (j : Nat) (hj : width n≤j) :
      one p (early p h e) n v j=scan (seed p n v) j := if_pos (.inr hj)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [load,show width n+2+l=width n+l+2 by omega,push,eq _ (by omega),eq _ (by omega),
    eq _ (by omega)]
  exact congrFun (invert (seed p n v)) (width n+l+2)

theorem finite (a : width n+2≤i) : load p h e n v i=false := by
  rw [unchanged _ _ _ _ a,raw_tail _ _ (by omega)]

theorem prepared₁ (a : i<width n) :
    atTime (load p h e n v) (date₁ n) i=one p (early p h e) n v i := by
  rw [date₁,observe _ _ _ _ (by omega) a]
  exact congrFun (recover _) _

theorem prepared₂ (a : i<width n) :
    atTime (load p h e n v) (date₂ n) i=read₂ p (early p h e) n v i := by
  rw [date₂,observe _ _ _ _ (by omega) (by omega),sample₂ _ _ _ a]
  change scan (scan (push _)) i=_
  rw [recover]

theorem prepared₃ (a : i<width n) :
    atTime (load p h e n v) (date₃ n) i=read₃ p (early p h e) n v i := by
  rw [date₃,observe _ _ _ _ (by omega) (by omega),sample₃ _ _ _ a]
  change scan (scan (scan (push _))) i=_
  rw [recover,two]
  have eq : edit₂ (early p h e) n (scan (one p (early p h e) n v))=
      scan (one p (early p h e) n v) :=
    natural₂ _ (fun _ b => (report p (early p h e) v b).equalB)
      (fun _ b => (report p (early p h e) v b).branch)
  rw [eq]

theorem loaded_value (a : k<n) :
    atTime (load p h e n v) (date₃ n) (index k+41)=reduce p h e v (k+1) := by
  rw [prepared₃ _ _ _ _ (site a (by decide)),(physical _ _ _ a).output,
    early_carry,early_step,reduce]

theorem active (op : Op) (t : Mask) (b : Bool) :
    (read op t b 8).z.bit=(t.second ^^ !b) := by
  rcases op with ⟨x,y,c⟩
  rcases t with ⟨r,s,m,d⟩
  cases x <;> cases m <;> cases b <;>
    simp [read,cross,patch,later,code,ready,Carry.next,Carry.bit]

theorem thirdB (t : Masks) (a : k<n) :
    read₃ p t n v (index k+7)=((t k).second ^^ !carry p t v k) := by
  rw [sample₃ _ _ _ (site a (by decide)),(local_read _ _ _ a (show 7<42 by decide)).2.2]
  exact active _ _ _

theorem raw_load (a : k<n) :
    load p h e n v (index k+7)=((p k).a ^^ h k) ∧
    load p h e n v (index k+20)=(e k ^^ (p k).diff) := by
  let t := early p h e
  let x := seed p n v
  have eq (r : Nat) (u : r<42) (s : r≠7) (d : r≠20) :
      one p t n v (index k+r)=scan x (index k+r) := by
    rw [one,edit_first _ _ a u,patch,if_neg s,if_neg d]
  have changeAt (r : Nat) (u : r+2<42)
      (s : r≠7) (d : r≠20) (s' : r+1≠7) (d' : r+1≠20) :
      load p h e n v (index k+(r+2))=
        (one p t n v (index k+(r+2)) ^^ scan x (index k+(r+2)) ^^ x (index k+(r+2))) := by
    rw [load,← Nat.add_assoc]
    change push (one p t n v) (index k+r+2)=_
    have l := congrFun (invert x) (index k+r+2)
    rw [push] at l
    rw [push,show index k+r+1=index k+(r+1) by omega,
      eq _ (by omega) s' d',eq _ (by omega) s d,← l]
    simp [Bool.xor_assoc,Nat.add_assoc]
  have f := report p t v a
  have g : one p t n v (index k+7)=h k := by rw [one,edit_first _ _ a (by decide)];rfl
  have j : one p t n v (index k+20)=e k := by rw [one,edit_first _ _ a (by decide)];rfl
  have y := changeAt 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z := changeAt 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show 5+2=7 by rfl] at y
  rw [show 18+2=20 by rfl] at z
  unfold x at *
  rw [y,z,g,j,f.xorB,f.operand,raw_cell _ _ a (by decide),raw_cell _ _ a (by decide)]
  simp [code,Op.diff,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

end Rule30.Twin

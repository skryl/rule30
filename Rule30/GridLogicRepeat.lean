import Rule30.GridLogicTwin

/-!
Two consecutive unmasked XOR writes at the same site. The first
fresh digit then determines which later literal can change the
next operand. No further assumptions on the tape are needed.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Wire.Head (lag operand)
open DelayWord (replace)

def directLink (x : Row) : Prop := step (replace x 1 (!x 1)) 1= !step x 1

theorem sensitive (y : Row) : directLink y ↔ y 2=false := by
  rw [directLink,immediate]
  exact (show ∀ u v : Bool, (u ^^ !v)= !u ↔ v=false by decide) _ _

theorem double (k : Binary) (s : Batch) (w : Digits) :
    let x := twin k s w
    let a := run x 39
    let b := run x 40
    let c := run x 41
    let f := binary k s
    a 1=f ∧ a 2=false ∧ b 1=(f ^^ w 0) ∧ b 2=false ∧
      c 1=(f ^^ w 0 ^^ w 1) ∧ c 2=w 0 ∧ directLink a ∧ directLink b := by
  let a := run (twin k s w) 39
  let b := step a
  let f := binary k s
  obtain ⟨r,q,g,h,j,l⟩ := fields k s w
  have b0 : b 0=w 1 := by
    change (a (-1) ^^ (a 0 || a 1))=_
    unfold a
    rw [r,q,g]
    exact (show ∀ a b c : Bool,((a || b) ^^ c ^^ (a || b))=c by decide) _ _ _
  have b1 : b 1=(f ^^ w 0) := by
    change (a 0 ^^ (a 1 || a 2))=_
    unfold a
    rw [q,g,h,Bool.or_false,Bool.xor_comm]
  have b2 : b 2=false := by
    change (a 1 ^^ (a 2 || a 3))=false
    unfold a
    rw [h,j,g,Bool.false_or,Bool.xor_self]
  have b3 : b 3=f := by
    change (a 2 ^^ (a 3 || a 4))=f
    unfold a
    rw [l,h,Bool.false_xor]
  refine ⟨g,h,b1,b2,?_,?_,(sensitive _).mpr h,(sensitive _).mpr b2⟩
  · change (b 0 ^^ (b 1 || b 2))=_
    rw [b0,b1,b2,Bool.or_false,Bool.xor_comm]
  change (b 1 ^^ (b 2 || b 3))=_
  rw [b1,b2,b3,Bool.false_or]
  exact (show ∀ a b : Bool,(a ^^ b ^^ a)=b by decide) _ _

def delay (w : Digits) : Nat := if w 0 then 2 else 1

theorem selects (k : Binary) (s : Batch) (w : Digits) :
    let x := twin k s w
    let y := run x 41
    let z := twin k s (Wire.Head.flip w (1+delay w))
    let r := delay w
    lag y 1=r ∧ run x (41+r) 1=(y 1 ^^ operand y 1) ∧
      run (replace y 1 (!y 1)) r 1= !run x (41+r) 1 ∧
      (∀ u<41+r,run x u 1=run z u 1) ∧
      lag (run z 41) 1=r ∧ operand y 1≠operand (run z 41) 1 ∧
      run x (41+r) 1≠run z (41+r) 1 := by
  let x := twin k s w
  have e : lag (run x 41) 1=delay w := by
    have q : run x 41 (1+1)=w 0 := (double k s w).2.2.2.2.2.1
    rw [lag,q,delay]
  have a := Wire.Head.execute x 1 41
  have b := (Wire.Head.used x 1 41).1
  rw [e] at a b
  refine ⟨e,a,b,?_⟩
  have h := Wire.Stream.tail 0 (packet (pairInput s))
    (Wire.Head.flipped (tape twinCode 29 (key k) (pairInput s) w) (29+1+(1+delay w)))
  rw [←fresh,show Wire.Stream.beginTime 0+(29+1+(1+delay w))=
    40+delay w by rw [show Wire.Stream.beginTime 0=9 from rfl];omega,←e] at h
  have u := Wire.Beat.fresh (k:=40) h
  dsimp only at u
  change (∀ i<41+lag (run x 41) 1, run x i 1=_) ∧
    _=lag (run x 41) 1 ∧ _ ∧
    run x (41+lag (run x 41) 1) 1≠run _ (41+lag (run x 41) 1) 1 at u
  rw [e] at u
  exact u

/-- If the first fresh digit can freely toggle site 0 while all sites
to its east agree, both settings cannot support a third immediate
sensitivity test. The two-tick route still works on the high setting. -/
theorem third_limit {x y : Row} (d : Rightmost x y 0) :
    ¬(directLink (run x 2) ∧ directLink (run y 2)) := by
  rw [sensitive,sensitive]
  rintro ⟨a,b⟩
  have g : run x 2 2≠run y 2 2 := (d.after 2).1
  exact g (a.trans b.symm)

end Rule30.Grid.Logic

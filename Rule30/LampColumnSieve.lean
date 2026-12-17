import Rule30.LampColumnTest

/-!
Thirteen columns suffice to rule out imitations, even with arbitrary
later tape bits. The finite calculation leaves both edges free after
every step. We pin site zero to the physical clock and one other site
to the specified trace. At the initial pass boundary we impose Ready.
-/
namespace Rule30.Quick.LampColumn

open StripBits

set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

private def startMask (j d h : Nat) :=
  let q := mask (h+1)
  let a := mask (h+3)
  let ok := (all ^^^ (q ^^^ mask (h+2))) &&& (q ||| (all ^^^ a))
  if j=1 ∧ d=0 then
    ok &&& (all ^^^ (q &&& ((all ^^^ a) &&& (all ^^^ mask (h+4)) &&& mask (h+5))))
  else ok

private def filter (j d t h : Nat) :=
  let k := t-d
  let pin := if clock t then mask h else all ^^^ mask h
  let sample := if t<d ∨ k=11 ∨ k=13 then all else
    if (0x10255:Nat).testBit k then mask (h+j) else all ^^^ mask (h+j)
  pin &&& sample &&& (if t=0 then startMask j d h else all)

private def list (j d t : Nat) : Nat → List Nat
  | 0 => [filter j d t 0]
  | h+1 => filter j d t (h+1) :: list j d (t+1) h

private theorem reject : ∀ d : Fin 8, ∀ w : Bool,
    let j := if w then 8 else 1
    let h := d.val+17
    (search 1 h (list j d.val 0 h) 0).headD 1=0 := by decide +kernel

variable {x j d : Nat}

private theorem introMask (a : Ready x) (e : j=1 → d=0 → ¬done x) (h : Nat) :
    Has (startMask j d h) (frame (row x) 0 h) := by
  have r (i : Nat) (hi : i<5) :
      frame (row x) 0 h ((h+(i+1))%13)=x.testBit i := by
    rw [site _ _ _ _ (by omega),show ((0+(i+1):Nat):Int)=1+↑i by omega]
    exact right 0 x i
  have v : (x.testBit 0 || !x.testBit 2)=true := by
    cases s : x.testBit 0
    · rw [a.2 s];rfl
    rfl
  unfold Has startMask
  dsimp only
  split
  · next l =>
      have p := Bool.eq_false_iff.mpr (show mark x≠true from e l.1 l.2)
      simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,full,mask_bit,
        r 0 (by decide),r 1 (by decide),r 2 (by decide),r 3 (by decide),r 4 (by decide),
        a.1,Bool.xor_self,Bool.true_xor,Bool.not_false,v,Bool.true_and]
      change (!mark x)=true
      rw [p];rfl
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,full,mask_bit,
    r 0 (by decide),r 1 (by decide),r 2 (by decide),a.1,Bool.xor_self,
    Bool.true_xor,Bool.not_false,v,Bool.true_and]

private theorem checkAt (a : Ready x) (e : j=1 → d=0 → ¬done x)
    (b : j<13) (r : reads j (run (row x) d)) (t h : Nat) (lt : t≤d+17) :
    Has (filter j d t h) (frame (run (row x) t) 0 h) := by
  let u := run (row x) t
  have pin : frame (run (row x) t) 0 h (h%13)=clock t := by
    have eq := a.phase (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at eq
    rw [show h%13=(h+0)%13 by omega,site _ _ _ 0 (by decide)]
    change run (row x) t 0=_
    rw [eq,center,clock,clock,Nat.mod_mod]
  apply Has.and
  · apply Has.and
    · unfold Has
      cases c : clock t <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,
        full,mask_bit,pin,c] <;> rfl
    dsimp only
    split
    · exact full _
    next ne =>
      have z : tap (t-d) (u ↑j) := by
        have f := r (t-d) (by omega)
        rw [←run_add,show d+(t-d)=t by omega] at f
        exact f
      have v : frame (run (row x) t) 0 h ((h+j)%13)=(0x10255:Nat).testBit (t-d) := by
        rw [site _ _ _ _ b,Nat.zero_add]
        exact z.resolve_left (by omega) |>.resolve_left (by omega)
      unfold Has
      cases c : (0x10255:Nat).testBit (t-d) <;>
        simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,full,mask_bit,v,c] <;> rfl
  split
  · next z => subst t;exact introMask a e h
  exact full _

private theorem covered (a : Ready x) (e : j=1 → d=0 → ¬done x)
    (b : j<13) (r : reads j (run (row x) d)) (t h : Nat) (lt : t+h≤d+17) :
    Covers (run (row x) t) 0 h (list j d t h) := by
  induction h generalizing t with
  | zero => exact ⟨checkAt a e b r t 0 (by omega),trivial⟩
  | succ h ih => exact ⟨checkAt a e b r t (h+1) (by omega),ih (t+1) (by omega)⟩

private theorem size (j d t h : Nat) : (list j d t h).length=h+1 := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih => rw [list,List.length_cons,ih]

private theorem select (a : Ready x) (l : d<8) (p : j=1 ∨ j=8)
    (r : reads j (run (row x) d)) : j=1 ∧ d=0 ∧ done x := by
  apply Classical.byContradiction
  intro no
  have e : j=1 → d=0 → ¬done x := fun s t m => no ⟨s,t,m⟩
  have u := covered a e (by omega) r 0 (d+17) (by omega)
  apply u.sound (by rw [size];omega) 1 0
  rcases p with rfl|rfl
  · exact reject ⟨d,l⟩ false
  exact reject ⟨d,l⟩ true

theorem exactRead (a : Ready x) (t : Nat) :
    report (run (row x) t) ↔ LampRelay.literal.fires (run (row x) t) := by
  rw [LampRelay.timed a]
  constructor
  · intro e
    rw [show t=8*(t/8)+t%8 by omega,run_add,a.round] at e
    have z := select (a.stable (t/8)) (d:=t%8) (by omega) (j:=1) (Or.inl rfl) e
    exact ⟨t/8,by omega,(LampNand.zero_iff _).mpr z.2.2⟩
  rintro ⟨i,rfl,e⟩
  rw [a.round]
  exact emitted (a.stable _) ((LampNand.zero_iff _).mp e)

theorem east (a : Ready x) (t : Nat) : ¬reads 8 (run (row x) t) := by
  rw [show t=8*(t/8)+t%8 by omega,run_add,a.round]
  intro e
  have z := select (a.stable (t/8)) (d:=t%8) (by omega) (j:=8) (Or.inr rfl) e
  omega

theorem west (a : Ready x) (t : Nat) : ¬reads (-6) (run (row x) t) := by
  have c : ∀ d : Fin 8, ¬∀ i : Fin 8, tap i.val (wall ((d.val+i.val)%8) 6) :=
    by decide +kernel
  intro r
  apply c ⟨t%8,by omega⟩
  intro i
  have e := r i.val (by omega)
  rw [←run_add,show t+i.val=8*((t+i.val)/8)+(t+i.val)%8 by omega,a.phase _ _ (by omega),
    left _ _ (by decide)] at e
  change tap i.val (wall ((t%8+i.val)%8) 6)
  rw [show (t%8+i.val)%8=(t+i.val)%8 by omega]
  exact e

end Rule30.Quick.LampColumn

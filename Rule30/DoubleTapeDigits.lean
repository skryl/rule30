import Rule30.DoubleTapeStepper

/-! Couple the selectable arithmetic to a growing marker. Its first
three carrier rays are exactly Q, R, and the persistent output S.
Every deeper digit is available on the same orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays sample find)

def extended (p q r t s : Bool) := clear (input p q r t s) (-2)

variable {x : Row} {p q r t s : Bool}

theorem extended.ready (p q r t s : Bool) : Device (extended p q r t s) p q r t s := by
  have h := install p q r t s
  refine ⟨h.1,?_,?_⟩
  · intro i hi
    rw [extended,clear,if_neg (by omega)]
    exact h.2.1 i hi
  intro j hj
  rw [extended,clear,if_neg (by omega)]
  exact h.2.2 j hj

theorem extended.bank (p q r t s : Bool) :
    Bank (shift (extended p q r t s) (-202)) 0 := by
  have h (j : Int) (hj : j≤leftCell 0+1) :
      shift (input p q r t s) (-202) j=stock 0 j := by
    unfold leftCell at hj
    rw [shift,input,if_neg (by omega),stock,stock]
    exact bit.same (by omega)
  have eq : shift (extended p q r t s) (-202) =
      clear (shift (input p q r t s) (-202)) (leftCell 0) := by
    funext j
    simp only [shift,extended,clear,show j+ -202= -2 ↔ j=leftCell 0 by unfold leftCell;omega]
  rw [eq]
  exact Bank.install h

private theorem high (h : Device x p q r t s) : Returns x 190 16160 := by
  have v := h.next
  have top (a b c d e : Bool) (k : Fin 11) :
      (word a (!b) (c ^^ (a == b)) (d ^^ a) (e ^^ fire a b c d)).testBit (4+k.val)=
      (word a b c d e).testBit (4+k.val) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +revert +kernel
  intro j hj
  by_cases big : 201≤j
  · exact (v.2.2 _ big).trans (h.2.2 _ big).symm
  let i : Fin 11 := ⟨(j-190).toNat,by omega⟩
  rw [show j=(186:Int)+↑(4+i.val:Nat) by dsimp [i];omega]
  exact (v.2.1 (4+i.val) (by omega)).trans
    ((top _ _ _ _ _ i).trans (h.2.1 (4+i.val) (by omega)).symm)

private theorem displacements (h : Device x p q r t s) :
    frame x 16160 189≠x 189 ∧ frame x 32320 188≠x 188 ∧
    frame x 64640 187=x 187 ∧ frame x 64640 186≠x 186 := by
  have a := h.next.bits.2.1
  have b := h.next.next.bits.2.2.1
  have c := h.next.next.next.next.bits.2.2.2
  rw [←add] at b
  rw [←add,←add,←add] at c
  obtain ⟨_,f,g,i,j⟩ := h.bits
  change frame x 32320 188=_ at b
  change frame x 64640 187=_ ∧ frame x 64640 186=_ at c
  rw [a,b,c.1,c.2,f,g,i,j]
  cases p <;> cases q <;> cases r <;> cases t <;> cases s <;> decide

theorem Device.positions (h : Device x p q r t s) {a : Nat → Int} (v : Rays x 16160 a) :
    a 0=189 ∧ a 1=188 ∧ a 2=186 := by
  obtain ⟨f,g,i,j⟩ := displacements h
  have fst : a 0=189 := (v 0).unique ⟨f,fun k hk => high h k (by omega)⟩
  have snd : a 1=188 := by
    have l : a 1<a 0 := v.lower 0
    have b : 188≤a 1 := Int.le_of_not_gt (fun lt => g ((v 1).2 _ lt))
    omega
  have third : a 2=186 := by
    have l : a 2<a 1 := v.lower 1
    have b : 186≤a 2 := Int.le_of_not_gt (fun lt => j ((v 2).2 _ lt))
    by_cases e : a 2=187
    · have u := (v 2).1
      rw [e] at u
      exact False.elim (u i)
    omega
  exact ⟨fst,snd,third⟩

/-- The very same orbit has a selectable physical up/down counter and
an unbounded continuation. Every finite prefix of carry digits recovers
the operation number modulo its full period. -/
theorem digits (p q r t s : Bool) :
    let x := extended p q r t s
    ∃ a, Rays x 16160 a ∧ a 0=189 ∧ a 1=188 ∧ a 2=186 ∧
    ∀ i, Ready (cycle x i) p ∧
      value (cycle x i)=(value x+(if p then 1 else 3)*i)%4 ∧
      ∀ width, find x 16160 a 0 0 (sample x 16160 a 0 0 i) width=i%2^width := by
  let x := extended p q r t s
  have h := extended.ready p q r t s
  have ret : Returns (shift x (-202)) 392 (2020*8) := by
    intro j hj
    rw [move,shift,shift]
    exact high h _ (by omega)
  obtain ⟨b,v,_⟩ := carryRays (extended.bank p q r t s) ret (by decide)
  let a := fun k => b k+ -202
  have rays : Rays x 16160 a := by
    intro k
    have e := v k
    rw [move] at e
    refine ⟨e.1,?_⟩
    intro j hj
    unfold a at hj
    have z := e.2 (j+202) (by omega)
    rw [shift,shift,show j+202+ -202=j by omega] at z
    exact z
  obtain ⟨f,g,i⟩ := h.positions rays
  refine ⟨a,rays,f,g,i,?_⟩
  intro m
  obtain ⟨u,w⟩ := motion h.ready m
  refine ⟨u,w,?_⟩
  intro width
  apply rays.unique (Nat.mod_lt m (Nat.two_pow_pos width))
  intro k hk
  have e := rays.periodic 0 0 (m%2^width) width (m/2^width) k hk
  rw [Nat.mod_add_div] at e
  exact e.symm

/-- From count one in decrement mode, every fourth step enters
zero. Its physical zero flag complements digit two. At the next
such event, digit three has been conditionally written using that
new value of digit two. The conditional law repeats forever. -/
theorem spill (s : Bool) :
    let x := extended false true false true s
    ∃ a, Rays x 16160 a ∧ a 0=189 ∧ a 1=188 ∧ a 2=186 ∧
      ∀ m : Nat,
        let y := cycle x (4*m)
        let z := cycle x (4*m+1)
        let later := cycle x (4*m+5)
        value y=1 ∧ value z=0 ∧ frame y 3 187=true ∧
        z 186=(y 186 ^^ frame y 3 187) ∧
        later (a 3)=(z (a 3) ^^ (z 186 ^^ bias x 16160 a 2 16160)) := by
  let x := extended false true false true s
  have h := extended.ready false true false true s
  obtain ⟨a,v,f,g,j,_⟩ := digits false true false true s
  refine ⟨a,v,f,g,j,?_⟩
  intro m
  obtain ⟨am,bm,_,e,w⟩ := down h (4*m)
  have base : value x=1 := by
    unfold x
    rw [value,h.bits.2.1,h.bits.2.2.1]
    rfl
  have before : value (cycle x (4*m))=1 := am.trans (by rw [base];omega)
  have after : value (cycle x (4*m+1))=0 := bm.trans (by rw [before])
  refine ⟨before,after,e.trans (by rw [after];rfl),w,?_⟩
  have sampleAt (i k : Nat) :
      sample x 16160 a 2 16160 i k=cycle x (4*i+1) (a (2+k)) := by
    rw [sample,cycle,show 16160+16160*2^2*i=16160*(4*i+1) by omega]
  have next := (carry v 2 16160 m).2
  rw [sampleAt,sampleAt,sampleAt,show 4*(m+1)+1=4*m+5 by omega,
    show 2+0=2 by decide,j] at next
  exact next

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

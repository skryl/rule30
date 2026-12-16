import Rule30.CompassQueueFlareHeraldTrace

/-! Each table entry changes only the stated raw taps. All other
cells, east and west, come from the same unaltered evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
set_option Elab.async false

def triple (x : Row) (a : Int) := [x (a+5),x (a+3),x a]
def digits (u : Nat) := [u.testBit 2,u.testBit 1,u.testBit 0]
def untouched (x y : Row) (a : Int) :=
  ∀ j, j≠a → j≠a+3 → j≠a+5 → x j=y j

private theorem tailBits (u : Nat) (l : u<16) :
    [(scatter u).testBit 5,(scatter u).testBit 3,(scatter u).testBit 0]=digits u ∧
    (scatter u).testBit 6=u.testBit 3 := by
  have h : ∀ v : Fin 16,
      [(scatter v.val).testBit 5,(scatter v.val).testBit 3,(scatter v.val).testBit 0]=digits v.val ∧
      (scatter v.val).testBit 6=v.val.testBit 3 := by decide +kernel
  exact h ⟨u,l⟩

private theorem locations (x : Row) (a : Int) (d w : Nat) (j : Int)
    (e : a+↑d≤j) : patch x a d w j=(x j ^^ w.testBit (j-(a+↑d)).toNat) := by
  rw [patch,if_neg (by omega),Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show (j-a).toNat-d=(j-(a+↑d)).toNat by omega]

private theorem other (x : Row) (a : Int) (d w : Nat) (l : w<128)
    (holes : w.testBit 1=false ∧ w.testBit 2=false ∧ w.testBit 4=false)
    (j : Int) (e : j≠a+↑d) (f : j≠a+↑d+3) (g : j≠a+↑d+5)
    (h : j≠a+↑d+6 ∨ w.testBit 6=false) :
    patch x a d w j=x j := by
  by_cases r : j<a+↑d
  · exact plain _ r
  rw [locations _ _ _ _ _ (by omega)]
  suffices w.testBit (j-(a+↑d)).toNat=false by rw [this,Bool.xor_false]
  generalize u : (j-(a+↑d)).toNat=k
  by_cases b : 7≤k
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
      (Nat.pow_le_pow_right (show 0<2 by decide) b))
  rcases (show k=1 ∨ k=2 ∨ k=4 ∨ k=6 by omega) with rfl|rfl|rfl|rfl
  exact holes.1
  exact holes.2.1
  exact holes.2.2
  exact h.resolve_left (by omega)

private theorem threePins (x : Row) (a : Int) (d : Nat) (u : Nat) (l : u<16) (v : Nat) (p : v<16)
    (z : triple x (a+↑d)=digits v) :
    triple (patch x a d (scatter u ^^^ scatter v)) (a+↑d)=digits u := by
  have h := (tailBits u l).1
  have g := (tailBits v p).1
  simp only [triple,digits,List.cons.injEq] at z h g
  rw [triple,locations _ _ _ _ _ (by omega),locations _ _ _ _ _ (by omega),
    locations _ _ _ _ _ (by omega)]
  rw [show (a+↑d+5-(a+↑d)).toNat=5 by omega,
    show (a+↑d+3-(a+↑d)).toNat=3 by omega,show (a+↑d-(a+↑d)).toNat=0 by omega]
  simp only [digits,Nat.testBit_xor,z.1,z.2.1,z.2.2.1,h.1,h.2.1,h.2.2.1,
    g.1,g.2.1,g.2.2.1]
  have q : ∀ e f : Bool,(e ^^ (f ^^ e))=f := by decide
  rw [q,q,q]

theorem rewritten (n : Nat) (u : Fin 16) :
    let a := site n+183
    let y := rewrite n u
    y (a+6)::triple y a=u.val.testBit 3::digits u.val ∧
    ∀ j,j≠a → j≠a+3 → j≠a+5 → j≠a+6 → y j=run (board n true) 170 j := by
  let x := run (board n true) 170
  let a := site n+↑(183:Nat)
  have r : x (a+6)::triple x a=Siren.flag := by
    have q := (literal n).1
    simp only [tapsAt,List.map_cons,List.map_nil] at q
    simpa [x,a,triple,Int.add_assoc] using q
  have t : x (a+6)=false ∧ triple x a=digits 6 := List.cons.inj r
  refine ⟨congr (congrArg List.cons ?_) (threePins x _ 183 u.val u.isLt 6 (by decide) t.2),?_⟩
  · change patch x (site n) 183 _ (a+6)=_
    rw [locations _ _ _ _ _ (by unfold a;omega),t.1,
      show (a+6-(site n+↑(183:Nat))).toNat=6 by unfold a;omega,
      Nat.testBit_xor,(tailBits u.val u.isLt).2]
    simp [show (scatter 6).testBit 6=false by decide]
  intro j e f g h
  have b : ∀ v : Fin 16,let w := scatter v.val ^^^ scatter 6
                       w<128 ∧ w.testBit 1=false ∧ w.testBit 2=false ∧ w.testBit 4=false :=
    by decide +kernel
  exact other _ _ _ _ (b u).1 (b u).2 j e f g (.inl h)

theorem revised (n : Nat) (u : Fin 8) :
    let a := site n+195
    triple (revise n u) a=digits u.val ∧
    untouched (revise n u) (run (board n true) 182) a := by
  have h : triple (run (board n true) 182) (site n+↑(195:Nat))=digits 2 := by
    simpa [tapsAt,triple,digits,Int.add_assoc] using (literal n).2
  refine ⟨threePins _ _ _ u.val (by omega) _ (by decide) h,?_⟩
  intro j e f g
  have b : ∀ v : Fin 8,let w := scatter v.val ^^^ scatter 2
                       w<128 ∧ (w.testBit 1=false ∧ w.testBit 2=false ∧ w.testBit 4=false) ∧
                       w.testBit 6=false := by decide +kernel
  exact other _ _ _ _ (b u).1 (b u).2.1 j e f g (.inr (b u).2.2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald

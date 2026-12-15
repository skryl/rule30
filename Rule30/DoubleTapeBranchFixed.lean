import Rule30.DoubleTapeBranchFixedTable

/-! For odd B the two possible zero outcomes reach the very same cell.
The updated B controls whether to hold or toggle this target. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays)

variable {x : Row} {v d : Bool}

def Odd (x : Row) (v d : Bool) :=
  Pair x true true true true v ∧ x 183=true ∧ x 182=d ∧ x 181=d

private theorem fullChunk {u : Nat} (h : Strip x 21 u) (k : Nat) :
    Strip (frame x (101*k)) 21 (deepTrail u k) := by
  induction k generalizing x u with
  | zero => rw [Nat.mul_zero,Ruler.origin,deepTrail];exact h
  | succ k ih =>
    rw [show 101*(k+1)=101+101*k by omega,add,deepTrail]
    exact ih h.chunk

private theorem follow {u z : Nat} (h : Strip x 21 u) {l : List Nat}
    (e : checkTrail u z l=true) : Strip (cycle x (l.length+1)) 21 z := by
  induction l generalizing x u with
  | nil =>
    rw [checkTrail,beq_iff_eq] at e
    rw [←e]
    exact fullChunk h 160
  | cons a l ih =>
    rw [checkTrail,Bool.and_eq_true,beq_iff_eq] at e
    have t : Strip (cycle x 1) 21 a := e.1 ▸ fullChunk h 160
    rw [List.length_cons,show l.length+1+1=1+(l.length+1) by omega,cycle.plus]
    exact ih t e.2

private theorem Odd.word (h : Odd x v d) :
    Strip (attach x x 180 false) 21 (oddWord v d) := by
  have w := h.1.wide h.2.1 h.2.2.1
  refine ⟨by cases v <;> cases d <;> decide,?_,?_⟩
  · intro i hi
    change attach x x 180 false (180+↑i)=_
    match i with
    | 0 =>
      change attach x x 180 false 180=_
      rw [attach,if_neg (by decide),if_pos rfl]
      cases v <;> cases d <;> decide
    | 1 =>
      change attach x x 180 false 181=_
      rw [attach,if_pos (by decide),h.2.2.2]
      cases v <;> cases d <;> decide
    | k+2 =>
      have eq : oddWord v d/2/2=4*branchWord true true true true v+2*true.toNat+d.toNat := by
        cases v <;> cases d <;> decide
      rw [attach,if_pos (by omega),Nat.testBit_succ,Nat.testBit_succ,eq,
        show (180:Int)+↑(k+2:Nat)=182+↑k by omega]
      exact w.2.1 k (by omega)
  intro j hj
  rw [attach,if_pos (by omega)]
  exact w.2.2 j hj

private theorem response {t : Nat} {b : Bool}
    (h : frame (attach x x 180 false) t 180=b) :
    frame x t 180=(x 180 ^^ b) := by
  rw [attach.response] at h
  rw [←h]
  exact (show ∀ a c : Bool, c=(a ^^ (false ^^ (a ^^ c))) by decide) _ _

theorem Odd.step (h : Odd x v d) :
    Odd (cycle x 16) v (!d) ∧ cycle x 16 180=(x 180 ^^ d) ∧
      frame x 16184 180=(x 180 ^^ (!(v && d))) := by
  let y := attach x x 180 false
  obtain ⟨e,t⟩ := fixedTable v d
  have whole := follow h.word e
  rw [show (intermediateWords v d).length=15 by cases v <;> cases d <;> decide] at whole
  have test : (oddWord v (!d)+d.toNat).testBit 1=(!d) ∧
      (oddWord v (!d)+d.toNat).testBit 0=d := by
    cases v <;> cases d <;> decide
  have b : cycle y 16 181=(!d) := (whole.2.1 1 (by decide)).trans test.1
  have c : cycle y 16 180=d := (whole.2.1 0 (by decide)).trans test.2
  have high (j : Int) (hj : 181≤j) : y j=x j := if_pos (by omega)
  have z : frame (frame y 16160) 24 180=(!(v && d)) :=
    ((fullChunk h.word 160).slice 24 0 (by decide) (by decide)).trans t
  rw [←add] at z
  obtain ⟨p,q,r⟩ := h.1.sixteen
  exact ⟨⟨p,q.trans h.2.1,r.trans (congrArg Bool.not h.2.2.1),
    (Ruler.same high (16160*16) 181 (by decide)).symm.trans b⟩,
    response c,response z⟩

theorem Odd.blocks (h : Odd x v d) (m : Nat) :
    Odd (cycle x (16*m)) v (cycle x (16*m) 182) := by
  induction m with
  | zero => rw [Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin,h.2.2.1];exact h
  | succ m ih =>
    rw [Nat.mul_succ,cycle.plus,ih.step.1.2.2.1]
    exact ih.step.1

theorem pulse.time (x : Row) (m : Nat) :
    pulse x m=frame (cycle x (16*m)) 16184 := by
  rw [pulse,cycle.successor,←add]

theorem Odd.enable (h : Odd x v d) (m : Nat) :
    pulse x m 182=(cycle x (16*m) 182 ^^ (!v)) ∧
    pulse x (m+1) 180=(pulse x m 180 ^^ (!pulse x m 182)) := by
  let y := cycle x (16*m)
  have t := h.blocks m
  have a : second (cycle x (16*m+1))=2*v.toNat := by
    rw [cycle.successor,second,t.1.next.bits.1,t.1.next.bits.2]
    cases v <;> decide
  have b : pulse x m 182=(cycle x (16*m) 182 ^^ (!v)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := h.1.sequence h.2.1 m
    rw [a] at e
    exact e.trans (by rw [show decide (2*v.toNat=0)=(!v) by cases v <;> decide])
  refine ⟨b,?_⟩
  rw [b,pulse.time,pulse.time,Nat.mul_succ,cycle.plus,t.step.1.step.2.2,t.step.2.1,t.step.2.2]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (!(c && !b)))=
    ((a ^^ (!(c && b))) ^^ (!(b ^^ (!c)))) by decide) _ _ _

theorem Odd.position (h : Odd x v d) {a : Nat → Int} (g : Rays x 16160 a) : a 5=180 := by
  have fifth := (h.1.positions g).2.2.2.2
  have eq : cycle x 32 181=x 181 := by
    rw [show 32=16+16 by decide,cycle.plus,h.step.1.step.1.2.2.2,h.2.2.2,Bool.not_not]
  have diff : cycle x 32 180≠x 180 := by
    rw [show 32=16+16 by decide,cycle.plus,h.step.1.step.2.1,h.step.2.1]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ (!b))≠a by decide) _ _
  have upper : a 5<a 4 := g.lower 4
  have lower : 180≤a 5 := Int.le_of_not_gt (fun lt => diff ((g 5).2 _ lt))
  by_cases e : a 5=181
  · have t := (g 5).1
    rw [e] at t
    exact False.elim (t eq)
  omega

def twin (v : Bool) := machine true v false

theorem twin.ready (v : Bool) : Odd (twin v) v false ∧ twin v 180=true := by
  obtain ⟨h,a,b⟩ := machine.ready true v false
  refine ⟨⟨h,a,b,?_⟩,?_⟩ <;>
    rw [twin,machine,clear,if_neg (by decide),if_neg (by decide),paired,if_neg (by decide)] <;>
    decide

theorem twin.first (v : Bool) :
    pulse (twin v) 0 182=(!v) ∧ pulse (twin v) 0 180=false := by
  obtain ⟨h,a⟩ := twin.ready v
  have b := (h.enable 0).1
  rw [Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin,h.2.2.1] at b
  refine ⟨b.trans (by simp),?_⟩
  rw [pulse.time,Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin,h.step.2.2,a]
  cases v <;> decide

theorem twin.only (j : Int) (h : j≠184) : twin false j=twin true j := by
  have eq (i : Fin 17) (hi : i.val≠0) :
      (branchWord true true true true false).testBit i.val=
      (branchWord true true true true true).testBit i.val := by
    decide +revert +kernel
  rw [twin,twin,machine,machine,clear,clear]
  split
  · rfl
  split
  · rfl
  rw [paired,paired]
  split
  · exact eq ⟨(j-184).toNat,by omega⟩ (by simp;omega)
  rfl

theorem twin.synchronous (m : Nat) :
    pulse (twin false) m 182=(!pulse (twin true) m 182) := by
  have a := (twin.ready false).1
  have b := (twin.ready true).1
  have same : cycle (twin false) (16*m) 182=cycle (twin true) (16*m) 182 := by
    induction m with
    | zero =>
      rw [Nat.mul_zero,cycle,cycle,Nat.mul_zero,Ruler.origin,Ruler.origin,a.2.2.1,b.2.2.1]
    | succ m ih =>
      rw [Nat.mul_succ,cycle.plus,cycle.plus,(a.blocks m).step.1.2.2.1,
        (b.blocks m).step.1.2.2.1,ih]
  rw [(a.enable m).1,(b.enable m).1,same]
  exact (show ∀ p : Bool, (p ^^ !false)=(!(p ^^ !true)) by decide) _

theorem twin.parity (m : Nat) :
    pulse (twin false) m 180=(pulse (twin true) m 180 ^^ decide (m%2=1)) := by
  have a := (twin.ready false).1
  have b := (twin.ready true).1
  induction m with
  | zero => rw [(twin.first false).2,(twin.first true).2];decide
  | succ m ih =>
    rw [(a.enable m).2,(b.enable m).2,twin.synchronous,ih,
      show decide ((m+1)%2=1)=(!decide (m%2=1)) by
        by_cases e : m%2=1
        · rw [decide_eq_true e,decide_eq_false (by omega : ¬(m+1)%2=1)];rfl
        rw [decide_eq_false e,decide_eq_true (by omega : (m+1)%2=1)];rfl]
    exact (show ∀ p q r : Bool, ((p ^^ q) ^^ (!(!r)))=
      ((p ^^ (!r)) ^^ (!q)) by decide) _ _ _

/-- Change only B's high bit. At each common observation time the two
decrements give opposite zero outcomes and opposite hold/toggle choices.
The target starts equal, then differs on precisely the odd blocks. -/
theorem contrast :
    let x := twin false
    let y := twin true
    (∀ j≠184, x j=y j) ∧ second x=1 ∧ second y=3 ∧
    pulse x 0 180=false ∧ pulse y 0 180=false ∧
    ∀ m, second (cycle x (16*m+1))=0 ∧ second (cycle y (16*m+1))=2 ∧
      pulse x m 182=(!pulse y m 182) ∧
      pulse x (m+1) 180=(pulse x m 180 ^^ (!pulse x m 182)) ∧
      pulse y (m+1) 180=(pulse y m 180 ^^ (!pulse y m 182)) ∧
      pulse x m 180=(pulse y m 180 ^^ decide (m%2=1)) := by
  have a := (twin.ready false).1
  have b := (twin.ready true).1
  have small : second (twin false)=1 := by
    rw [second,a.1.bits.1,a.1.bits.2];rfl
  have big : second (twin true)=3 := by
    rw [second,b.1.bits.1,b.1.bits.2];rfl
  refine ⟨twin.only,small,big,(twin.first false).2,(twin.first true).2,?_⟩
  intro m
  obtain ⟨_,_,_,e,f,_⟩ := a.1.sequence a.2.1 m
  obtain ⟨_,_,_,g,h,_⟩ := b.1.sequence b.2.1 m
  rw [e,small] at f
  rw [g,big] at h
  refine ⟨f,h,twin.synchronous m,(a.enable m).2,(b.enable m).2,?_⟩
  exact twin.parity m

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

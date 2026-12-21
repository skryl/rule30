import Rule30.BobbinLogicReturnCyclerTwinFactor

/-! A unit of zero mass can still shift the write phase. For a
halting query only one further tape symbol can matter. If five
does not divide the radix, a distant perturbation can match even
the shift without changing the queried computation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
open Action (act rep)
open Energy (mass)
open Calls.Ages
set_option Elab.async false

theorem vanished {w : Tape} (e : mass w=0) (n : Nat) : Fold.Same (rep w (5*n)) [] := by
  have b : Fold.Same (rep w 5) [] := by
    have r : act (rep w 5) [0]=[0] := Affine.hidden w [0] 1 (by decide)
    rw [act,List.cons.injEq] at r
    have j := mass.length (rep w 5) 0
    rw [mass.repEq,e,Nat.mul_zero] at j
    exact (show ∀z : State, z.write=0 → z.ones=[] → z=send 0 [] from
      by rintro ⟨p,u⟩ hp hu;dsimp at hp hu;rw [hp,hu];rfl)
      _ r.1 (List.length_eq_zero_iff.mp j)
  rw [rep.mul]
  induction n with
  | zero => rfl
  | succ n ih => exact b.join ih

theorem reduced {w : Tape} (e : mass w=0) (n : Nat) :
    Fold.Same (rep w n) (rep w (n%5)) := by
  have h := (Fold.Same.refl (rep w (n%5))).join (vanished e (n/5))
  rw [←rep.add,Nat.mod_add_div,List.append_nil] at h
  exact h

theorem matchNumber {a b : List Bool} (h : a.headD false=b.headD false) (k n : Nat) :
    ∃x, (number k a+k^n*x)%5=number k b%5 := by
  by_cases e : k%5=0
  · refine ⟨0,?_⟩
    rw [Nat.mul_zero,Nat.add_zero,reading k a,reading k b,h]
    rw [Nat.add_mod,Nat.add_mod (k*number k b.tail),Nat.mul_mod k,Nat.mul_mod k,e,
      Nat.zero_mul,Nat.zero_mul]
  have j := powerMod e n
  have p (u v r : Fin 5) (h : r.val≠0) :
      ∃x : Fin 5,(u.val+r.val*x.val)%5=v.val := by
    exact ⟨r*r*r*(v-u),(show ∀u v r : Fin 5, r.val≠0 →
      (u.val+r.val*(r*r*r*(v-u)).val)%5=v.val by decide) u v r h⟩
  obtain ⟨x,z⟩ := p ⟨_,Nat.mod_lt (number k a) (by decide)⟩
    ⟨_,Nat.mod_lt (number k b) (by decide)⟩ ⟨_,Nat.mod_lt (k^n) (by decide)⟩ j
  refine ⟨x.val,?_⟩
  dsimp only at z
  rw [Nat.add_mod,Nat.mul_mod (k^n),Nat.mod_eq_of_lt x.isLt]
  rw [Nat.add_mod] at z
  simpa only [Nat.mod_mod] using z

theorem align {w : Tape} (e : mass w=0) {a b : List Bool}
    (h : a.headD false=b.headD false) (k n : Nat) :
    ∃x, Fold.Same (rep w (number k a+k^n*x)) (rep w (number k b)) := by
  obtain ⟨x,j⟩ := matchNumber h k n
  refine ⟨x,(reduced e _).thenEq ?_⟩
  rw [j]
  exact (reduced e _).flip

variable {σ : Type} {p : Table σ} {u : Program σ} {c t : Config σ} {x y : Nat} {z : State}

theorem Extended.read (h : Extended p u c x y z) :
    (children z.ones)[2]?=some true ↔ p c.state c.head=none := by
  rw [Outcome.read h]
  cases p c.state c.head <;> simp

theorem Extended.answer (a : passes p u) {n : Nat}
    (h : Extended p u c (u.radix^n*x) (u.radix^n*y) z) :
    detected u z n ↔ HaltsBy p c n := by
  induction n generalizing c x y z with
  | zero =>
    simpa only [detected,Nat.le_zero,Nat.mul_zero,turns,HaltsBy,exists_eq_left] using h.read
  | succ n ih =>
    rw [later,h.read,HaltsBy]
    cases e : p c.state c.head with
    | none => simp
    | some d =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
      have j := h.next a e
      cases f : d.left <;> simp only [f,Bool.false_eq_true,if_false,if_true] at j <;>
        rw [Nat.mul_left_comm (u.radix*u.radix)] at j <;> simpa using ih j

def stack (west : Bool) (c : Config σ) := if west then c.west else c.east

theorem matchMemory (west : Bool)
    (s : c.state=t.state) (i : c.head=t.head) (o : stack (!west) c=stack (!west) t)
    (e : mass (unitAt (layoutAt u c) west)=0)
    (h : (stack west c).headD false=(stack west t).headD false) (n : Nat) :
    ∃x y, Fold.Same (extra u c (u.radix^n*x) (u.radix^n*y)) (memory u t) := by
  obtain ⟨x,g⟩ := align e h u.radix n
  cases west
  · refine ⟨0,x,?_⟩
    simp only [extra,memory,layoutAt,word,unitAt,stack,Bool.not_false,if_true,Bool.false_eq_true,
      if_false,Nat.mul_zero,Nat.add_zero,s,i] at o g ⊢
    rw [o]
    exact ((Fold.Same.refl _).join g).join (Fold.Same.refl _)
  · refine ⟨x,0,?_⟩
    simp only [extra,memory,layoutAt,word,unitAt,stack,Bool.not_true,if_true,Bool.false_eq_true,
      if_false,Nat.mul_zero,Nat.add_zero,s,i] at o g ⊢
    rw [o]
    exact ((((Fold.Same.refl _).join g).join (Fold.Same.refl _)).join
      (Fold.Same.refl _)).join (Fold.Same.refl _)

theorem erased (a : passes p u) (west : Bool)
    (s : c.state=t.state) (i : c.head=t.head) (o : stack (!west) c=stack (!west) t)
    (e : mass (unitAt (layoutAt u c) west)=0)
    (h : (stack west c).headD false=(stack west t).headD false) (n : Nat) :
    HaltsBy p c n ↔ HaltsBy p t n := by
  obtain ⟨x,y,g⟩ := matchMemory west s i o e h n
  let z := scan 0 (install p u t)
  have b : Ready p u t z := opened p u t
  have j : Extended p u c (u.radix^n*x) (u.radix^n*y) z := by
    unfold Extended
    rw [s,i]
    refine ⟨fun l => ?_,b.2⟩
    obtain ⟨w,r,k⟩ := b.1 l
    exact ⟨w,r,k.thenEq g.flip⟩
  exact (j.answer a).symm.trans (recognizes a b n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo

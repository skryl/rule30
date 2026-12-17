import Rule30.LampRailGate

/-!
The two operands of the adder set the phase. Two ones select phase
one, two zeros phase three, and a mixed pair phase five. The timing
rule covers every enabled short pass and every subsequent low alarm,
including one immediately after a recovery pass.
-/
namespace Rule30.Quick.LampRail
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def slot (x : Nat) :=
  if augend x && addend x then 1 else if augend x || addend x then 5 else 3

def required (x : Nat) := (enable x && !mark x) || mark (Quick.next x)

def change (x t : Nat) :=
  (sweep x (t-1)).testBit 0=enable x ∧ (sweep x t).testBit 0=(!enable x)

def opens (x t : Nat) := blank (sweep x t)=true

instance (x t : Nat) : Decidable (change x t) := by unfold change;infer_instance
instance (x t : Nat) : Decidable (opens x t) := by unfold opens;infer_instance

private theorem schedule : ∀ i : Fin 8, ∀ j : Fin 1024, let x := i.val+8*j.val
    Ready x → required x=true → opens x (slot x) := by decide +kernel

private theorem phases : ∀ i : Fin 512, ∀ s t : Fin 3, let x := i.val
    Ready x → opens x (1+2*s.val) → change x (1+2*s.val) ∧
      (opens x (1+2*t.val) → s.val=t.val) := by decide +kernel

variable {x y t s n : Nat}

theorem valid (x : Nat) : phase (slot x) := by
  unfold slot phase
  repeat' first | split | decide

private theorem sameOpening (h : Agree x y 9) (l : phase t) :
    opens x t ↔ opens y t := by
  have a : Agree (sweep x t) (sweep y t) 4 := Agree.sweep (h.smaller (by unfold phase at l;omega))
  rw [opens,opens,blank,blank,a 1 (by decide),a 2 (by decide),a 3 (by decide)]

theorem scheduled (h : Ready x) (e : required x=true) : opens x (slot x) := by
  let y := x%2^13
  have a : Agree x y 13 := Agree.truncate x 13
  have z : y<8192 := Nat.mod_lt _ (by decide)
  have b : Agree y x 13 := fun i l => (a i l).symm
  have g := schedule ⟨y%8,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at g
  rw [show y%8+8*(y/8)=y by omega] at g
  have p : Agree (Quick.next x) (Quick.next y) 5 := a.sweep
  have r : slot x=slot y := by
    unfold slot augend addend
    rw [a 2 (by decide),a 3 (by decide),a 4 (by decide)]
  rw [sameOpening (a.smaller (by decide)) (valid x),r]
  apply g (b.ready (by decide) h)
  rw [required,enable,a 0 (by decide),a.mark (by decide),p.mark (by decide)] at e
  exact e

theorem unique (h : Ready x) (l : phase t) (e : opens x t) :
    change x t ∧ ∀ s, phase s → opens x s → t=s := by
  let y := x%2^9
  have a : Agree x y 9 := Agree.truncate x 9
  have r : Agree y x 9 := fun i k => (a i k).symm
  have f (s : Nat) (v : phase s) : change y t ∧ (opens y s → t=s) := by
    have c := phases ⟨y,Nat.mod_lt _ (by decide)⟩ ⟨t/2,by unfold phase at l;omega⟩
      ⟨s/2,by unfold phase at v;omega⟩
    dsimp only at c
    rw [show 1+2*(t/2)=t by unfold phase at l;omega,
      show 1+2*(s/2)=s by unfold phase at v;omega] at c
    have d := c (r.ready (by decide) h) ((sameOpening a l).mp e)
    exact ⟨d.1,fun k => by have z := d.2 k;unfold phase at l v;omega⟩
  refine ⟨?_,fun s v k => (f s v).2 ((sameOpening a v).mp k)⟩
  have g : Agree (sweep x t) (sweep y t) 1 := Agree.sweep (a.smaller (by unfold phase at l;omega))
  have k : Agree (sweep x (t-1)) (sweep y (t-1)) 1 :=
    Agree.sweep (a.smaller (by unfold phase at l;omega))
  rw [change,enable,g 0 (by decide),k 0 (by decide),a 0 (by decide)]
  exact (f t l).1

theorem open_iff (h : Ready x) (l : phase t) :
    openAt (run (row x) t) t ↔ opens x t := by
  have r : t<8 := by unfold phase at l;omega
  have a : LampMiss.slot t := by unfold phase at l;unfold LampMiss.slot;omega
  rw [openAt,and_iff_right l,h.partial t (by omega),LampMiss.phase a r,and_iff_right rfl]
  simp only [opens,blank,Bool.and_eq_true,Bool.not_eq_true',and_assoc]
  rfl

theorem recognized (h : Ready x) (p : openAt (run (row x) n) t) :
    n%8=t ∧ Gate (run (row x) n) t ∧
      run (row x) (n-1) 1=enable (word x (n/8)) ∧
      run (row x) n 1=(!enable (word x (n/8))) := by
  have l := p.1
  have a : LampMiss.slot t := by unfold phase at l;unfold LampMiss.slot;omega
  have e := h.phase (n/8) (n%8) (by omega)
  rw [show 8*(n/8)+n%8=n by omega] at e
  have r := p.2.1
  rw [e,LampMiss.phase a (by omega)] at r
  rw [r] at e
  refine ⟨r,?_,?_⟩
  · rw [e] at p ⊢
    exact tested p
  have g : openAt (run (row (word x (n/8))) t) t := by
    rw [←h.round,←run_add,show 8*(n/8)+t=n by omega]
    exact p
  have d := (unique (h.stable _) l ((open_iff (h.stable _) l).mp g)).1
  unfold phase at l
  rw [e,show n-1=8*(n/8)+(t-1) by omega,h.phase _ _ (by omega)]
  exact d

end Rule30.Quick.LampRail

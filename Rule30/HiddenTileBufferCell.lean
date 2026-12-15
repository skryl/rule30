import Rule30.HiddenTileBufferFlip

/-! One cell exposes the carry candidate, and one cell exposes
the actual carry after each command including resets. -/
namespace Rule30.HiddenTile.Buffer
open Pace
open Ruler (frame)
open Register (set)

variable {x y : Row} {j : Int} {e r : Bool} {a : Command} {u : Fin 3}

theorem Loaded.contact (h : Loaded x j r u) : x (j+5)=decide (u.val≠0) := by
  obtain ⟨_,i,l,w⟩ := h
  obtain ⟨f,g⟩ := onContact u ⟨i,l⟩
  exact (w _ f).trans g

theorem Loaded.actual (h : Loaded x j r u) :
    run x 48 (j-12)=result r u := by
  obtain ⟨i,l,w⟩ := h.history (t:=48) (by unfold finish;omega)
  obtain ⟨f,g⟩ := onOutput r u ⟨i,l⟩
  have z := (w _ f).trans g
  rwa [frame,show j-65+↑(5:Nat)+↑(48:Nat)=j-12 by omega] at z

theorem Ready.live (p : Ready x j e a y) :
    run x 782 (j-119)=(e || a.data) ∧ run x 830 (j-136)=a.next e := by
  have f := p.loaded.contact
  have g := p.loaded.actual
  rw [show j-124+5=j-119 by omega] at f
  rw [←run_add,show j-124-12=j-136 by omega] at g
  rw [f,g]
  obtain ⟨b,r⟩ := a
  cases e <;> cases b <;> cases r <;> exact ⟨rfl,rfl⟩

theorem clearBit (h : Loaded x j false u) (l : u.val≠0) :
    (afterFlip u 0).On (set x (j+5) false) (j-65) := by
  obtain ⟨p,i,f,v⟩ := h
  obtain ⟨z,t,w⟩ := flipEntry u l ⟨i,f⟩
  dsimp only at z t w
  refine ⟨i,z,?_⟩
  rw [t,w]
  apply join (small:=show word false<2^65 by decide)
  · intro k hk
    rw [Register.set,if_neg (by omega)]
    exact p k hk
  intro k hk
  rw [erase,Nat.testBit_xor,Register.set]
  by_cases g : k=5
  · have q := (onContact u ⟨i,f⟩).2
    dsimp only at q
    rw [g,if_pos (by omega),q,decide_eq_true l]
    rfl
  rw [if_neg (by omega),v _ hk,show (32:Nat)=2^5 by decide,Nat.testBit_two_pow,
    decide_eq_false (by omega)]
  simp

theorem altered (h : Loaded x j false u) (l : u.val≠0) (t : Nat) (s : t≤48) :
    (afterFlip u t).On (frame (set x (j+5) false) t) (j-65) := by
  induction t with
  | zero => rw [Ruler.origin];exact clearBit h l
  | succ t ih =>
    obtain ⟨i,k,v⟩ := ih (by omega)
    have z := List.all_eq_true.mp (checkedFlip u l ⟨t,s⟩) i (List.mem_range.mpr k)
    rw [Book.test,Bool.and_eq_true] at z
    exact Book.sound z.2 v

theorem Loaded.clear (h : Loaded x j false u) :
    (∀ t, t<48 → Strip (frame (set x (j+5) false) t) (j-65) 2 (tone false t)) ∧
    Signal (frame (set x (j+5) false) 48) (j-65) false := by
  by_cases g : u.val=0
  · have f := h.contact
    rw [decide_eq_false (by omega)] at f
    have a : set x (j+5) false=x := by
      funext i
      rw [Register.set]
      split
      · rename_i e
        rw [e,f]
      rfl
    rw [a]
    have z := h.out
    rw [result,decide_eq_false (by omega)] at z
    exact ⟨fun _ l => h.pair (by unfold finish;omega),z⟩
  constructor
  · intro t s
    obtain ⟨i,k,v⟩ := altered h g t (by omega)
    have z := List.all_eq_true.mp (checkedFlip u g ⟨t,s⟩) i (List.mem_range.mpr k)
    rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
    exact v.trim z.1.1 z.1.2
  refine ⟨fun _ l => False.elim (Nat.not_lt_zero _ l),?_⟩
  rw [show wait false=0 by decide,Ruler.origin]
  have z := altered h g 48 (by decide)
  rw [afterFlip] at z
  split at z <;> exact z

end Rule30.HiddenTile.Buffer

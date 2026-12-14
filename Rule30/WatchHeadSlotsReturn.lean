import Rule30.WatchHeadSlotsScan

/-!
Every earlier occupied slot is scanned and temporarily complemented.
During the countdown the same rays are taken in reverse order. The
following allocation sees all the prior slots restored and the newly
allocated slot now occupied.
-/
namespace Rule30.HeadSlots
open HeadContact
open HeadRates (shift)
open HeadEquity (cross)
open Ruler (frame add)

variable {x : Row} {r n i : Nat} {s : State}

theorem lower (s : State) (i : Nat) (l : i≤s.gap) :
    s.visit (s.gap-i)=⟨s.slots,i⟩ ∧ s.elapsed (s.gap-i)=46*(2^s.gap-2^i) := by
  have g (k : Nat) (b : k+i=s.gap) :
      s.visit k=⟨s.slots,i⟩ ∧ s.elapsed k=46*(2^s.gap-2^i) := by
    clear l
    induction k generalizing i with
    | zero =>
      rw [show i=s.gap by omega,State.visit,State.elapsed,Nat.sub_self,Nat.mul_zero]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨a,d⟩ := ih (i+1) (by omega)
      have p : 2^(i+1)≤2^s.gap := Nat.pow_le_pow_right (by decide) (by omega)
      rw [State.visit,State.elapsed,a,d,show State.next ⟨s.slots,i+1⟩=⟨s.slots,i⟩ by
        simp [State.next]]
      refine ⟨rfl,?_⟩
      rw [Nat.pow_succ] at p ⊢
      simp only [State.ticks,State.blocks,Nat.add_sub_cancel]
      omega
  exact g _ (by omega)

theorem Engine.lower (h : Engine x r n s) (l : i≤s.gap) :
    let t := 46*(2^s.gap-2^i)
    Engine (Rule30.run x t) (r+t) n ⟨s.slots,i⟩ := by
  have g := h.run (s.gap-i)
  rwa [(HeadSlots.lower _ _ l).1,(HeadSlots.lower _ _ l).2] at g

theorem Engine.back (h : Engine x r n s) (e : s.gap=0) (l : i<free s.slots) :
    let j := free s.slots
    let a := frame (shift x r) 46
    let b := frame a (46*(2^j-2^i))
    let c := frame a (46*2^j)
    readSlot n a i=false ∧ writeSlot n a i=true ∧ hits n b i ∧
      readSlot n b i=writeSlot n a i ∧ writeSlot n b i=false ∧
      readSlot n c i=writeSlot n b i := by
  let j := free s.slots
  have f := (first s.slots).2 i l
  have q := (h.lookup e).2.2.2.2.2 i (Nat.le_of_lt l)
  dsimp only at q ⊢
  rw [f] at q
  have d := (h.valid.issue e).2.1
  have k := h.step.lower (i:=i) (by omega)
  dsimp only at k
  have g := k.hit
  have p := k.contact (i:=i) (Nat.le_refl i)
  dsimp only at p g
  have z := (h.cycle e).1
  have v := (z.lookup rfl).2.2.2.2.2 i (Nat.le_trans (Nat.le_of_lt l) (Nat.le_of_lt (farther _)))
  dsimp only at v
  rw [allocated,if_neg (by omega),f,Int.natCast_add,←cross,←add,
    Nat.add_comm (46*2^free s.slots) 46,add] at v
  have t : s.ticks=46 := by simp [State.ticks,State.blocks,e]
  rw [d,t,Int.natCast_add,←cross,Int.natCast_add,←cross] at g p
  rw [decide_eq_true rfl,decide_eq_false (by omega)] at p
  exact ⟨q.1,q.2,g,p.2.1.trans q.2.symm,p.2.2,v.1.trans p.2.2.symm⟩

theorem Engine.reuse (h : Engine x r n s) (e : s.gap=0) :
    let j := free s.slots
    let k := free (s.slots+2^j)
    let a := frame (shift x r) 46
    let b := frame a (46*2^j)
    j<k ∧ hits n a j ∧ writeSlot n a j=false ∧ visits n b j ∧
      readSlot n b j=writeSlot n a j ∧ hits n b k ∧
      (∀ t,0<t → t<2^j → ¬visits n (frame a (46*t)) j) := by
  have p := (h.lookup e).2.2.2.1
  have g := (h.cycle e).1
  have v := (g.lookup rfl).2.2.2.1
  have u := (h.lookup e).2.2.2.2.2 (free s.slots) (Nat.le_refl _)
  dsimp only at v u p ⊢
  rw [Int.natCast_add,←cross,←add,Nat.add_comm (46*2^free s.slots) 46,add] at v
  rw [(first _).1] at u
  refine ⟨farther _,p,u.2,?_⟩
  rw [h.exactRow,←one] at p ⊢
  have t := (train n).reuse (n:=s.phase+1) (i:=free s.slots) p.1
  rw [Train.phase_add] at t
  rw [h.exactRow,←one] at v
  refine ⟨t.1,t.2.1,v,?_⟩
  intro k a b
  have w := t.2.2 k a b
  rw [Train.phase_add] at w
  exact w

end Rule30.HeadSlots

import Rule30.ForwardLoomSpindleArrival

/-! Prefix the consumer by an arbitrary finite sequence of quiet
storage and update operations. Its input is the actual final slots.
The control uses the operation list alone, independently of all
three initial bits and of the outcome. -/
namespace Rule30.ForwardLoom.Spindle.Chain
open HiddenTile.Holly (cost)
open HiddenTile.Holly.Home.Nine
open Bobbin (stride)

def control (f : Schedule) (m : Nat) : Feed :=
  fun j => if j<7*m then feed f j else Nand.control (j-7*m)
def Loaded (x : Row) (f : Schedule) (m : Nat) (s : Slots) :=
  Aligned x (control f m) 0 (code s)
def Quiet (f : Schedule) (m : Nat) := ∀j,j<m → f j≠.sense

variable {x : Row} {f : Schedule} {m n t : Nat} {s : Slots}

theorem repeats (f : Schedule) (m : Nat) : Repeats (control f m) (7*m+14) 7 := by
  refine ⟨by decide,fun j l => ?_⟩
  rw [control,control,if_neg (by omega),if_neg (by omega),
      show j+7-7*m=j-7*m+7 by omega,Nand.repeats.2 _ (by omega)]

theorem earlier (f : Schedule) (s : Slots) (l : n≤7*m) :
    state (control f m) 0 (code s) n=state (feed f) 0 (code s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,state,ih (by omega),Nat.zero_add,control,if_pos (by omega)]

theorem Loaded.before (g : Loaded x f m s) (l : n≤m) :
    read (run x (stride*n))=eval f s n := by
  have q := Aligned.after g (7*n)
  rw [earlier _ _ (by omega),computed,orbit,
    show period*(7*n)=stride*n by unfold stride period;omega] at q
  exact Nand.output q

theorem Loaded.release (g : Loaded x f m s) :
    Aligned (run x (stride*m)) Nand.control 0 (code (eval f s m)) := by
  have q := Seven.rebased (Aligned.after g (7*m))
  have e : Seven.shifted (control f m) (7*m)=Nand.control := by
    funext n
    rw [Seven.shifted,control,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [earlier _ _ (by omega),computed,orbit,Nat.zero_add,e,
    show period*(7*m)=stride*m by unfold stride period;omega] at q
  exact q

theorem Loaded.early (g : Loaded x f m s) (a : Quiet f m) (l : t<stride*m) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have u : ¬found x t := by
    intro h
    obtain ⟨j,q,r⟩ := (Aligned.decode g t).mp h
    have b : j<7*m := by unfold anchor period at q;unfold stride at l;omega
    rw [earlier _ _ (by omega),control,if_pos b] at r
    have e : j%7=0 := Decidable.byContradiction fun z => (Nat.ne_of_lt (quiet f z)) r.1
    rw [show j=7*(j/7) by omega,selected] at r
    exact a _ (by omega) r.1
  exact ⟨u,fun v => u (confirmed v)⟩

theorem Loaded.consumer (g : Loaded x f m s) {a b : Bool} (e : eval f s m=Nand.pending a b) :
    Nand.Loaded (run x (stride*m)) a b := by
  have q := g.release
  rw [e] at q
  exact q

end Rule30.ForwardLoom.Spindle.Chain

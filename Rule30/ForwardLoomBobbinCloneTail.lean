import Rule30.ForwardLoomBobbinCloneResult

/-! An extending prefix emits a stream of successive increments.
Under any repeated history of at most four sweeps, its increments
from generation 58 onward follow one fixed substitution. Each
enabled letter alone preserves all phase boundaries, and no later
increment contains a shifting three at generation boundaries. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below)
set_option Elab.async false

def orbit (s w : Tape) : Nat → Tape
  | 0 => w
  | n+1 => below (orbit s w n) s

variable {s w y : Tape} {m : Meter}

theorem increments (e : below w s=w++y) (n : Nat) :
    act (orbit s w n) s=(gen (act w s,y) n).1 ∧
      orbit s w (n+1)=orbit s w n ++ (gen (act w s,y) n).2 := by
  induction n with
  | zero => exact ⟨rfl,e⟩
  | succ n ih =>
    rw [gen.add _ n 1]
    change _= (arc _ _).1 ∧ _=_ ++ (arc _ _).2
    rw [arc_eq]
    rw [show orbit s w (n+1+1)=below (orbit s w (n+1)) s from rfl,ih.2,Action.append,below.product,ih.1,←ih.2]
    exact ⟨rfl,rfl⟩

theorem preserve (c : certificate m s=true) (e : enabled m w=true) :
    act w s=s ∧ enabled m (below w s)=true ∧ (3 : Digit) ∉ w := by
  induction w with
  | nil => rw [Action.none,empty];exact ⟨rfl,rfl,by simp⟩
  | cons r w ih =>
    rw [enabled,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
    have i : (3 : Digit) ≠ r := by
      intro h
      rw [←h] at e
      exact Nat.lt_irrefl 0 e.1
    obtain ⟨a,b,_⟩ := letter c r e.1
    obtain ⟨f,g,h⟩ := ih e.2
    refine ⟨?_,?_,by simp [i,h]⟩
    · rw [show r::w=[r]++w from rfl,Action.append,a,f]
    · rw [show r::w=[r]++w from rfl,below.product,a,
        enabled,List.all_append,Bool.and_eq_true]
      exact ⟨b,g⟩

theorem settled (c : certificate m s=true) (e : enabled m w=true) (n : Nat) :
    gen (s,w) n=(s,orbit s w n) ∧ enabled m (orbit s w n)=true := by
  induction n with
  | zero => exact ⟨rfl,e⟩
  | succ n ih =>
    obtain ⟨f,g,_⟩ := preserve c ih.2
    rw [gen.add _ n 1,ih.1]
    change arc _ _=_ ∧ _
    rw [arc_eq,f]
    exact ⟨rfl,g⟩

/-- The prefix need not preserve the entering phases. All motion
of the exit vector ceases by the 58th generation. -/
theorem tail (l : s.length≤4) (e : below w s=w++y) :
    ∃ q v m, certificate m q=true ∧ ∀n,
      act (orbit s w (58+n)) s=q ∧
      orbit s w (58+n+1)=orbit s w (58+n) ++ orbit q v n ∧
      enabled m (orbit q v n)=true ∧ (3 : Digit) ∉ orbit q v n ∧
      act (orbit q v n) q=q := by
  have h := crossing l e
  generalize d : gen (act w s,y) 58=z at h
  obtain ⟨q,v⟩ := z
  obtain ⟨m,c,b⟩ := h
  refine ⟨q,v,m,c,?_⟩
  intro n
  have a := increments e (58+n)
  obtain ⟨r,t⟩ := settled (s:=q) (w:=v) c b n
  obtain ⟨f,_,g⟩ := preserve c t
  rw [gen.add _ 58 n,d,r] at a
  exact ⟨a.1,a.2,t,g,f⟩

/- Even a one-digit initial block can have a changing exit phase
at generation 57. The uniform 58 bound for fixed external histories
cannot be lowered. This history need not close autonomously. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem sharp :
    ∃ s w y : Tape, s.length=4 ∧ below w s=w++y ∧
      act (orbit s w 57) s≠act (orbit s w 58) s := by
  let s : Tape := [4,4,2,3]
  let w : Tape := [0]
  let v := arc s w
  have a : below w s=w++v.2.tail := by decide +kernel
  refine ⟨s,w,v.2.tail,rfl,a,?_⟩
  have b : gen (act w s,v.2.tail) 57=([0,0,3,0],[3]) := by decide +kernel
  rw [(increments a 57).1,(increments a 58).1,gen.add _ 57 1,b]
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Clone

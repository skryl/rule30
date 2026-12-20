import Rule30.BobbinRelayRailTwinStageLatchStockInput
import Rule30.BobbinRelayRailTwinStageLatchRun

/-!
A single finite change of the uniform stock suffices for all visits.
The deadline is supplied twice, at the rear and in the stock. Only
the front count is independent of the chosen deadline.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

variable {x y : Tape} {n m i j r : Nat} {b : Bool}

theorem loaded (h : State x n i j b) (w : Window x n 2932 (plate (fire j b))) :
    Loaded x n (fire j b) := by
  refine ⟨w,?_⟩
  cases b with
  | true =>
    have e := h.valid rfl
    subst j
    have z := BackHigh.active (i:=1) h.back w
    rw [←restBack] at z
    exact (At.take z).1
  | false =>
    cases j with
    | zero =>
      have z := passSpecial h.back w
      rw [←restBack] at z
      exact (At.take z).1
    | succ j =>
      have z := passPositive (j:=j+1) h.back w
      rw [show j+1+22=23+j by omega,cat] at z
      exact (At.take z).1

theorem start (h : State x n i j b) (s : drop (passes x 26) n=supply j b) :
    drop x n=script j b :=
  install (loaded h (head h.back (fun k l => (congrFun s k).trans (view _ _ k l)))) s

theorem input (h : State (steps x 26) n i j b) (s : drop x n=supply j b) :
    drop (steps x 26) n=script j b := start h (by rw [reverse_cancel];exact s)

structure Ready (x : Tape) (n i j : Nat) (b : Bool) : Prop where
  state : State x n i j b
  side : 2≤n
  enough : 4≤i
  rest : drop x n=script j b

theorem Ready.current (h : Ready x n i j b) : Loaded x n (fire j b) :=
  loaded h.state (Stage.unpack (h.rest.trans (unfoldScript _ _))).1

theorem Ready.run (h : Ready x n i j b) :
    Ready (passes x 345) (n+2932)
      ((if fire j b then 0 else i)+155) (j-1) (b || (j==0)) := by
  have a := h.current
  refine ⟨?_,by omega,by omega,advance a h.rest⟩
  have w := a.shape
  have u := h.state
  cases b with
  | true =>
    have e := u.valid rfl
    subst j
    exact runSleep h.side u w
  | false =>
    cases j with
    | zero => exact runClear h.side h.enough u w
    | succ j => exact runPositive h.side u w

def visit (x : Tape) (k : Nat) := passes x (345*k)
def cut (n k : Nat) := n+2932*k

theorem Ready.count (h : Ready x n i j false) (k : Nat) (l : k≤j) :
    Ready (visit x k) (cut n k) (i+155*k) (j-k) false := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := ih (by omega)
    rw [show j-k=j-(k+1)+1 by omega] at a
    rw [visit,cut,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,passes_add,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact a.run

theorem Ready.sleep (h : Ready x n i 0 true) (k : Nat) :
    Ready (visit x k) (cut n k) (i+155*k) 0 true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [visit,cut,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,passes_add,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact ih.run

theorem Ready.after (h : Ready x n i j false) (k : Nat) (l : j<k) :
    Ready (visit x k) (cut n k) (155*(k-j)) 0 true := by
  have e := h.count j (by omega)
  rw [Nat.sub_self] at e
  have a : Ready (passes (visit x j) 345) (cut n j+2932) 155 0 true := e.run
  have z := a.sleep (k-(j+1))
  unfold cut visit at *
  rw [←passes_add,←passes_add,show 345*j+(345+345*(k-(j+1)))=345*k by omega,
    show n+2932*j+2932+2932*(k-(j+1))=n+2932*k by omega,
    show 155+155*(k-(j+1))=155*(k-j) by omega] at z
  exact z

theorem Ready.schedule (h : Ready x n i j false) (l : Nat) :
    Path x n (fun k => k==j) l := by
  intro k _
  dsimp only
  by_cases a : k≤j
  · have e : fire (j-k) false=(k==j) := by
      by_cases q : k=j
      · subst k; simp [fire]
      · rw [fire,beq_eq_false_iff_ne.mpr (by omega : j-k≠0),beq_eq_false_iff_ne.mpr q];rfl
    rw [←e]; exact (h.count k a).current
  have e : (k==j)=false := beq_eq_false_iff_ne.mpr (by omega)
  rw [e]
  exact (h.after k (by omega)).current

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock

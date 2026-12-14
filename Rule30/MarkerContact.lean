import Rule30.RoundTrip
import Rule30.Cascade

/-!
First contact between a light-speed signal and a right-moving bit.
The receiver samples one six-site word relative to the current
register position. Before contact, the data is still readable
throughout its positive-speed trajectory.
-/
namespace Rule30.Marker
open RightMemory

theorem periodic (n t : Nat) : col (n+101) t=col n t := by
  have h := repeats (n+1) (by omega)
  rw [show n+1+101=n+101+1 by omega] at h
  exact congrArg (fun p => p.2.testBit t) h

theorem mod_col (n t : Nat) : col n t=col (n%101) t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<101
    · rw [Nat.mod_eq_of_lt small]
    have e := periodic (n-101) t
    rw [Nat.sub_add_cancel (by omega : 101≤n)] at e
    rw [e,ih (n-101) (by omega),show (n-101)%101=n%101 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem inner : ∀ n : Fin 101, ∀ d : Fin 9,
    localRule (col (n.val+2) d.val) (col (n.val+1) d.val) (col n.val d.val) =
      col (n.val+1) (d.val+1) := by decide +kernel

private theorem equation (n d : Nat) (hd : d<9) :
    localRule (col (n+2) d) (col (n+1) d) (col n d)=col (n+1) (d+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<101
    · exact inner ⟨n,small⟩ ⟨d,hd⟩
    let m := n-101
    have h := ih m (by unfold m;omega)
    rw [show n=m+101 by unfold m;omega,show m+101+2=m+2+101 by omega,
      show m+101+1=m+1+101 by omega,periodic,periodic,periodic,periodic]
    exact h

private theorem edge : ∀ d : Fin 9, ∀ b : Bool,
    localRule (col 1 d.val) (col 0 d.val) ((response b).testBit d.val)=
      col 0 (d.val+1) := by decide +kernel

variable {x y : Row} {b : Bool} {j : Int} {d k : Nat}

theorem columns (h : Ready y j b) (d : Nat) (hd : d<10) (n : Nat) :
    run y d (j-n)=col n d := by
  induction d generalizing n with
  | zero => exact h.1 _
  | succ d ih =>
    rw [run,step,show j-↑n-1=j-↑(n+1:Nat) by omega,ih (by omega),ih (by omega)]
    cases n with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero,h.read (by omega)]
      exact edge ⟨d,by omega⟩ b
    | succ n =>
      rw [show j-↑(n+1:Nat)+1=j-n by omega,ih (by omega)]
      exact equation n d (by omega)

theorem position (h : Ready y 0 b) (t i : Nat) :
    run y t (↑(t/10)-i)=col i (t%10) := by
  have g := columns (h.travel (t/10)) (t%10) (by omega) i
  rw [←run_add,show 10*(t/10)+t%10=t by omega,Int.zero_add] at g
  exact g

def Same (x y : Row) (j : Int) := ∀ i : Int, j<i → x i=y i

theorem Same.next (s : Same x y j) : Same (step x) (step y) (j+1) := by
  intro i hi
  rw [step,step,s _ (by omega),s _ (by omega),s _ (by omega)]

theorem Same.later (s : Same x y j) (t : Nat) : Same (run x t) (run y t) (j+t) := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    rw [show j+↑(t+1:Nat)=j+t+1 by omega]
    exact ih.next

theorem Same.front (s : Same x y j) (e : x j≠y j) (t : Nat) :
    run x t (j+t)≠run y t (j+t) := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    rw [run,run,step,step,show j+↑(t+1:Nat)-1=j+t by omega,
      s.later t (j+↑(t+1:Nat)) (by omega),s.later t (j+↑(t+1:Nat)+1) (by omega)]
    have diff : ∀ a b c d : Bool, a≠b → localRule a c d≠localRule b c d := by decide
    exact diff _ _ _ _ ih

def launch (k : Nat) : Int := -9*(k:Int)-5

def seen (x : Row) (t : Nat) :=
  ∀ i : Fin 6, run x t (↑(t/10)-i.val)=(3:Nat).testBit i.val

private theorem absent : ∀ d : Fin 10, ¬∀ i : Fin 6,
    col i.val d.val=(3:Nat).testBit i.val := by decide +kernel

theorem no_contact (h : Ready y 0 b) (t : Nat) : ¬seen y t := by
  intro a
  apply absent ⟨t%10,by omega⟩
  intro i
  rw [←position h]
  exact a i

theorem silent (h : Ready y 0 b) (s : Same x y (launch k)) (t : Nat) (ht : t<10*k) :
    ¬seen x t := by
  intro a
  by_cases near : t+1=10*k
  · have e := a ⟨0,by decide⟩
    change run x t (↑(t/10)-↑(0:Nat))=true at e
    rw [s.later t _ (by unfold launch;omega),position h,show t%10=9 by omega] at e
    contradiction
  apply no_contact h t
  intro i
  rw [←s.later t _ (by unfold launch;omega)]
  exact a i

theorem first (h : Ready y 0 b) (s : Same x y (launch k))
    (e : x (launch k)≠y (launch k)) : seen x (10*k) := by
  intro i
  rw [show 10*k/10=k by omega]
  by_cases at5 : i.val=5
  · have z := s.front e (10*k)
    rw [show launch k+↑(10*k:Nat)=↑(10*k/10:Nat)-↑(5:Nat) by unfold launch;omega,
      position h,show (10*k)%10=0 by omega,show 10*k/10=k by omega] at z
    rw [at5]
    exact Bool.eq_false_iff.mpr z
  have cert : ∀ r : Fin 5, col r.val 0=(3:Nat).testBit r.val := by decide +kernel
  rw [s.later (10*k) _ (by unfold launch;omega)]
  have u := position h (10*k) i.val
  rw [show 10*k/10=k by omega,show (10*k)%10=0 by omega] at u
  exact u.trans (cert ⟨i.val,by omega⟩)

theorem intact (h : Ready y 0 b) (s : Same x y (launch k)) (i : Nat) (hi : i≤k) :
    run x (10*i+2) (i+1)=b := by
  rw [s.later _ _ (by unfold launch;omega)]
  simpa using h.sample i

end Rule30.Marker

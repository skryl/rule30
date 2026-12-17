import Rule30.TrackQuorumBankCost

/-! Distinguishing hidden rows through future measurements at site one.
If two memories merge, their neighbors must remain indistinguishable on
all common continuations. One freshly chosen site-zero bit can remove
Rule 30's center mask without changing the next site to the east. -/
namespace Rule30.TrackQuorum.Bank.Cost
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable {α : Type} {m : Meter α} {x y z : Row} {T lag t k : Nat}

theorem first (h : Exact m x lag) (a : West x y) (b : West x z)
    (e : memory m y T=memory m z T) (l : T≤t)
    (s : ∀u,T≤u → u<t → run y u 0=run z u 0) :
    run y t 1=run z t 1 := by
  obtain ⟨v,d,c⟩ := feed z t (lag+1) (fun u => run y u 0)
  have r : memory m y T=memory m v T := e.trans (d.later.memory m l).symm
  rw [←d.later.same t 1 (by omega)]
  apply agree (h _ a) (h _ (d.west b)) r l
  intro u w p
  by_cases g : u<t
  · rw [d.later.before g,s u w g]
  exact (c u (by omega) (by omega)).symm

/-- Only samples through tick t-j are relevant to site j at date t.
The original histories need only agree on the part after memory date T. -/
theorem east (h : Exact m x lag) (j : Nat) (a : West x y) (b : West x z)
    (e : memory m y T=memory m z T) (l : T≤t) (g : T+j≤t+1)
    (s : ∀u,T≤u → u+j≤t → run y u 0=run z u 0) :
    run y t j=run z t j := by
  induction j using Nat.strongRecOn generalizing y z t with
  | ind j ih =>
    match j with
    | 0 => exact s t l (by omega)
    | 1 => exact first h a b e l (fun u v w => s u v (by omega))
    | j+2 =>
      let d := t-(j+1)
      have f : T≤d := by unfold d;omega
      obtain ⟨u,c,v⟩ := force y d 1 (fun _ => t) (fun _ => false)
      have p := v d (by omega) (by omega)
      rw [show (t:Int)-↑d=↑(j+1:Nat) by unfold d;omega] at p
      obtain ⟨w,r,z₁⟩ := feed z d (t+2) (fun k => run u k 0)
      have a₁ := c.west a
      have b₁ := r.west b
      have e₁ : memory m u T=memory m w T := by
        rw [c.later.memory m f,r.later.memory m f,e]
      have same (k : Nat) (o : T≤k) (n : k≤t+1) : run u k 0=run w k 0 := by
        by_cases y₁ : k<d
        · rw [c.later.before y₁,r.later.before y₁]
          exact s k o (by unfold d at y₁;omega)
        exact (z₁ k (by omega) (by omega)).symm
      have left := ih j (by omega) a₁ b₁ e₁ l (by omega)
        (fun k o n => same k o (by omega))
      have center := ih (j+1) (by omega) a₁ b₁ e₁ l (by omega)
        (fun k o n => same k o (by omega))
      have after := ih (j+1) (by omega) a₁ b₁ e₁ (t:=t+1) (by omega) (by omega)
        (fun k o n => same k o (by omega))
      rw [run,run,step,step,localRule,localRule,←center,p,
        show (↑(j+1:Nat):Int)-1=j by omega,
        show (↑(j+1:Nat):Int)+1=↑(j+2:Nat) by omega,←left,
        Bool.false_or,Bool.false_or,Bool.xor_right_inj] at after
      rw [←c.later.same t (↑(j+2:Nat)) (by unfold d;omega),
        ←r.later.same t (↑(j+2:Nat)) (by unfold d;omega)]
      exact after

theorem ray (h : Exact m x lag) (a : West x y) (b : West x z)
    (e : memory m y T=memory m z T) (k : Nat) :
    frame (run y T) k 1=frame (run z T) k 1 := by
  rw [frame,frame,←run_add,←run_add,show (1:Int)+↑k=↑(k+1:Nat) by omega]
  exact east h _ a b e (by omega) (by omega) (fun _ _ r => False.elim (by omega))

theorem pair (h : Exact m x lag) (a : West x y) (b : West x z)
    (e : memory m y T=memory m z T) (c : run y T 0=run z T 0) (k : Nat) :
    frame (run y T) k 0=frame (run z T) k 0 ∧
    frame (run y T) k 1=frame (run z T) k 1 := by
  refine ⟨?_,ray h a b e k⟩
  rw [frame,frame,←run_add,←run_add,Int.zero_add]
  exact east h _ a b e (by omega) (by omega) (fun u l r => by rw [show u=T by omega];exact c)

end Rule30.TrackQuorum.Bank.Cost

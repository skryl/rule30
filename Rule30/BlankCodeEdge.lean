import Rule30.BlankCodeBasic

/-!
In the frame moving west one site per tick, a leading 1 after a
blank half-line prevents any fixed time shift from preserving a
sufficiently long prefix. The spatial inverse uses only a pair of
matching windows of length twice the time shift.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

open Center
open Center.Reverse (word short)

def rim (x : Row) (t : Nat) : Row := fun i => run x t (i-↑t)

theorem rim_add (x : Row) (t h : Nat) :
    rim (rim x t) h = rim x (t+h) := by
  induction h with
  | zero => funext j;simp [rim,run]
  | succ h ih =>
    funext j
    have a := congrFun ih (j-2)
    have c := congrFun ih (j-1)
    have e := congrFun ih j
    simp only [rim] at a c e ⊢
    rw [←Nat.add_assoc,run,run,step,step]
    rw [show j-↑(h+1)-1=j-2-↑h by omega,show j-↑(h+1)=j-1-↑h by omega,
      show j-1-↑h+1=j-↑h by omega,a,c,e]
    congr 1 <;> congr 1 <;> omega

theorem edge (e : Edge x b) (t : Nat) : Edge (rim x t) b := by
  exact ⟨(e.after t).1,fun i l => (e.after t).2 _ (by omega)⟩

theorem follow (x : Row) (t : Nat) (j : Int) :
    rim x (t+1) j = (rim x t (j-2) ^^ (rim x t (j-1) || rim x t j)) := by
  simp only [rim]
  rw [run,step,localRule,show j-↑(t+1)-1=j-2-↑t by omega,show j-↑(t+1)=j-1-↑t by omega,
    show j-1-↑t+1=j-↑t by omega]

def limit (t : Nat) := 2^(2*t)+2*t

theorem restless (h : 0<t) (e : Edge x b) :
    ¬ ∀ i : Int, i<b+↑(limit t) → rim x t i=x i := by
  intro off
  obtain ⟨l,r,lt,top,s⟩ := Cascade.duplicate (2^(2*t))
    (fun j => word x (b+j) (2*t)) (fun j => short _ _ _)
  let p := r-l
  let c := b+l
  have base : Spatial x c (c+2*t-1) p := by
    intro i u v
    let j := (i-c).toNat
    have a : j<2*t := by unfold j;omega
    have z := congrArg (fun w : Nat => w.testBit j) s
    change (word x (b+l) (2*t)).testBit j = (word x (b+r) (2*t)).testBit j at z
    rw [word_bit _ _ a,word_bit _ _ a, show b+↑l+↑j=i by unfold j c at *;omega,
      show b+↑r+↑j=i+↑p by unfold p j c at *;omega] at z
    exact z
  have west (n : Nat) : Spatial x (c-n) (c+2*t-1) p := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro j u v
      by_cases a : c-n≤j
      · exact ih j a v
      apply recover_bit (t:=t) (fun k l r => ih k (by omega) (by omega))
      have y := off (j+2*t) (by unfold limit c at *;omega)
      have z := off (j+↑p+2*t) (by unfold limit p c at *;omega)
      rw [rim,show j+2*t-↑t=j+↑t by omega] at y
      rw [rim,show j+↑p+2*t-↑t=j+↑t+↑p by omega] at z
      rw [y,z,show j+↑p+2*t=j+2*t+↑p by omega]
      exact ih _ (by omega) (by omega)
  have w := west r (b-p) (by unfold c p;omega) (by unfold c p;omega)
  rw [Int.sub_add_cancel,e.1,e.2 _ (by unfold p;omega)] at w
  contradiction

end Rule30.BlankCode

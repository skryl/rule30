import Rule30.ForwardLoomBraidScanFold

/-! If the two ends of the Rule 110 input repeat, the folded Rule 30
scan admits a seed with periodic exteriors. The western period may
depend on the input. -/
namespace Rule30.ForwardLoom.Braid.Scan.Fold

def Tails (v : Row) (n p : Nat) := 0<p ∧
  (∀j ≥ (n:Int),v (j+↑p)=v j) ∧ (∀j ≤ -(n:Int),v (j-↑p)=v j)

variable {v : Row} {n p : Nat}

theorem Tails.copied (h : Tails v n p) (k : Nat) (l : 6*(n+1)≤k) :
    input v (k+6*p)=input v k := by
  rw [input,input,address,address,center,center]
  by_cases b : k/3%2=0
  · rw [if_pos (by omega),if_pos b]
    exact (congrArg v (show (↑((k+6*p)/3/2:Nat):Int)-1+↑((k+6*p)%3) =
      ↑(k/3/2:Nat)-1+↑(k%3)+↑p by omega)).trans (h.2.1 _ (by omega))
  rw [if_neg (by omega),if_neg b]
  exact (congrArg v (show -(↑((k+6*p)/3/2:Nat):Int)-1-1+↑((k+6*p)%3) =
    -↑(k/3/2:Nat)-1-1+↑(k%3)-↑p by omega)).trans (h.2.2 _ (by omega))

theorem Tails.west (h : Tails v n p) :
    ∃ u r : Nat, 0<r ∧ u+r≤24*(6*(n+1)+6*p)+2^(30*(6*(n+1)+6*p)) ∧
      ∀ e : Row, ∀ j : Int, j≤ -1-↑u → seed v e (j-r)=seed v e j :=
  periodicTail (w:=input v) (s:=6*p) (n:=6*(n+1)) (by have := h.1;omega) h.copied

theorem Tails.install (h : Tails v n p) :
    ∃ (x : Row) (u r : Nat), 0<r ∧
      (∀ j : Int, j≤ -1-↑u → x (j-r)=x j) ∧
      (∀ j : Int, 7≤j → x j=false) ∧
      ∀ j : Int, run x (45*slot j+11) (-27*↑(slot j)-1)=step110 v j := by
  obtain ⟨u,r,a,_,b⟩ := h.west
  exact ⟨seed v (fun _ => false),u,r,a,b _,east _ _,whole _ _⟩

end Rule30.ForwardLoom.Braid.Scan.Fold

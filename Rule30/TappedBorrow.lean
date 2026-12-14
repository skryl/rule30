import Rule30.TappedRoute
import Rule30.RulerReturn

namespace Rule30.Ruler.Tapped

private theorem pulse {d : Stream} {i j : Nat} (lt : i<j)
    (p : d (i+1) = !d i) (q : d (j+1) = !d j) :
    ∃ k, i≤k ∧ k≤j ∧ d k=false ∧ d (k+1)=true := by
  by_cases a : d i=false
  · exact ⟨i,by omega,by omega,a,by rw [p,a];rfl⟩
  have f : d (i+1)=false := by simp [p,a]
  apply Classical.byContradiction
  intro neg
  have same (m : Nat) (l : i+1≤m) (u : m≤j+1) : d m=false := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases b : m=i
      · rw [b];exact f
      have r := ih (by omega) (by omega)
      by_cases z : d (m+1)=false
      · exact z
      exact False.elim (neg ⟨m,by omega,by omega,r,by simp [z]⟩)
  rw [same j (by omega) (by omega),same (j+1) (by omega) (by omega)] at q
  contradiction

variable (e : Engine) (i t : Nat)

/-- Flip just one physical bit. The adjacent site has a differing
update from equal old values in every window of two source periods. -/
theorem raw (on : e.flag=true) (u : Nat) :
    let j := e.fromSite i
    let x := frame e.x t
    let y := Channel.flipAt x j
    ∃ k, u≤k ∧ k<u+2*e.spacing i ∧
      frame x k (j+1)=false ∧ frame x k j ≠ frame y k j ∧
      frame x k (j-1) = frame y k (j-1) ∧
      frame x (k+1) (j-1) ≠ frame y (k+1) (j-1) := by
  let j := e.fromSite i
  let x := frame e.x t
  let y := Channel.flipAt x j
  let P := e.spacing i
  let g := e.gate (e.tap i)
  have pos : 0<P := Tapped.pos e i
  have ge : g<P := Nat.lt_trans (Nat.lt_succ_self _) (e.before i).2
  have next (m : Nat) : frame e.x (P*m+g) (j+1)=false := by
    have h := (e.fires on i m).2.1
    rw [frame,show j+1+↑(P*m+g)=e.location i m+1 by
      change j+1+↑(P*m+g)=j+↑(P*m+g)+1;omega]
    exact h
  have edge : Rightmost x y j := by
    constructor
    · simp [y,Channel.flipAt]
    intro k hk
    simp [y,Channel.flipAt,show k≠j by omega]
  let d := Logic.delta x y (j+1)
  have advance (k : Nat) : d (k+1) = (d k ^^ !(frame x k (j+1))) := by
    apply Logic.step_delta
    rw [Int.add_sub_cancel];exact edge
  let m := (t+u)/P
  have div : P*m≤t+u ∧ t+u<P*m+P := by
    have md := Nat.mod_add_div (t+u) P
    have lt := Nat.mod_lt (t+u) pos
    unfold m;omega
  let n := if t+u≤P*m+g then m else m+1
  let a := P*n+g-t
  have reach : t+u≤P*n+g ∧ P*n+g<t+u+P := by
    unfold n;split
    · omega
    rw [Nat.mul_succ];omega
  have p : d (a+1) = !d a := by
    have eq : frame x a (j+1)=false := by
      rw [show x=frame e.x t by rfl,← add,show t+a=P*n+g by unfold a;omega,next]
    rw [advance,eq];simp
  have q : d (a+P+1) = !d (a+P) := by
    have eq : frame x (a+P) (j+1)=false := by
      rw [show x=frame e.x t by rfl,← add,
          show t+(a+P)=P*(n+1)+g by rw [Nat.mul_succ];unfold a;omega,next]
    rw [advance,eq];simp
  obtain ⟨k,lo,hi,s,b⟩ := pulse (i:=a) (j:=a+P) (by omega) p q
  have read := advance k
  rw [s,b] at read
  unfold d Logic.delta at s b
  rw [show j+1-2=j-1 by omega] at s b
  refine ⟨k,by unfold a at lo;omega,by change k<u+2*P;unfold a at hi;omega,?_,
    (front edge k).1,?_,?_⟩
  · exact (show ∀ b : Bool, true=(false ^^ !b) → b=false by decide) _ read
  · exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ s
  exact (show ∀ a b : Bool, (a ^^ b)=true → a≠b by decide) _ _ b

end Rule30.Ruler.Tapped

import Rule30.TrackSpoolQuotientDelayEdit

/-!
A physical edit at the generated mark reaches the same seam as the
ordinary pulse. Every other operand, all clocks and the receiver
preparation remain installed.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Bridge (Arrival)
open Ruler (frame)

def when (u : Code) := 1854+cost u+3247
def whereAt (j : Int) (w u : Code) := top j w-↑(width u)-4341+↑(when u)
def trial (x : Row) (j : Int) (w u : Code) (d : Bool) :=
  put (run (signal x j w) (when u)) (whereAt j w u) d

variable {x y : Row} {j l : Int} {p t k : Nat} {b : Bool} {u v : Code}

theorem move (h : Pulse x j p t) (e : ∀i,x i=y (i+l)) :
    Arrival y (j+l) p .low (t+22) := by
  have b (m : Nat) (i : Int) : run x m i=run y m (i+l) := by
    induction m generalizing i with
    | zero => exact e i
    | succ m ih =>
      rw [run,run,step,step,ih,ih,ih,
        show i-1+l=i+l-1 by omega,show i+1+l=i+l+1 by omega]
  have a (m : Nat) (i : Int) : frame x m i=frame y m (i+l) := by
    rw [frame,frame,b,show i+↑m+l=i+l+↑m by omega]
  refine ⟨?_,?_,h.2.2⟩
  · intro i r
    obtain ⟨q,s,d⟩ := h.1 i r
    refine ⟨q,?_,d⟩
    intro n z
    rw [show j+l+↑n=j+↑n+l by omega,←a]
    exact s n z
  intro n z
  rw [show j+l+↑n=j+↑n+l by omega,←a]
  exact h.2.1 n z

theorem site (j : Int) (u v : Code) (k : Nat) (b : Bool) :
    j+↑(when u)<whereAt j (u++(k,b)::v) u := by
  rw [whereAt,top,pack,(add _ _).1,(add u _).1,width]
  unfold space
  omega

theorem preserve (x : Row) (j : Int) (u v : Code) (k : Nat) (b d : Bool)
    (i : Int) (l : i<j+↑(when u)) :
    trial x j (u++(k,b)::v) u d i=run (signal x j (u++(k,b)::v)) (when u) i := by
  have e := site j u v k b
  rw [trial,put,if_neg (by omega)]

theorem literal (x : Row) (j : Int) (u v : Code) (k : Nat) (b : Bool) :
    let w := u++(k,b)::v
    let y := run (signal x j w) (when u)
    y (whereAt j w u)=b ∧ ∀i,trial x j w u (!b) i≠y i ↔ i=whereAt j w u := by
  obtain ⟨a,s⟩ := split_run x j u ((k,b)::v)
  rw [List.cons_append,Placed] at s
  have e : run (signal x j (u++(k,b)::v)) (when u) (whereAt j (u++(k,b)::v) u)=b :=
    raw a s.1
  refine ⟨e,?_⟩
  intro i
  rw [trial,put]
  by_cases f : i=whereAt j (u++(k,b)::v) u
  · simp [f,e]
  simp [f]

theorem timing (u v : Code) (k : Nat) (b d : Bool) :
    let w := u++(k,b)::v
    let w' := u++(k,d)::v
    when u+(cost ((k,d)::(v++tail w))-3247+22)=
      age w+3060*(bound w-sum w') := by
  let w := u++(k,b)::v
  let w' := u++(k,d)::v
  have r : age w=age w' := by
    have a : bound w=bound w' := by unfold w w';rw [(add u _).2.2.2.1,(add u _).2.2.2.1,bound,bound]
    have l : w.length=w'.length := by simp [w,w']
    have f : padding w=padding w' := by
      rw [padding,padding,(metrics w).2.1,(metrics w').2.1,l,a]
    rw [(dimensions w).2.2,(dimensions w').2.2,a,l,f]
  have same : tail w=tail w' := by
    unfold tail padding w w'
    rw [(add u _).2.1,(add u _).2.1,shift,shift]
  have c : bound w=bound w' := by unfold w w';rw [(add u _).2.2.2.1,(add u _).2.2.2.1,bound,bound]
  have e : cost (pack w')=cost u+cost ((k,d)::(v++tail w')) := by
    conv => lhs;arg 1;rw [pack];change (u++(k,d)::v)++tail w';rw [List.append_assoc,List.cons_append]
    exact (add _ _).2.2.2.2.2
  have m : 3247≤cost ((k,d)::(v++tail w')) := by rw [cons];unfold period fast;omega
  conv at e => lhs;rw [cost,(size w').1,(size w').2.1]
  change when u+(cost ((k,d)::(v++tail w))-3247+22)=age w+3060*(bound w-sum w')
  rw [r,c,same,age,when]
  omega

theorem effect (x : Row) (j : Int) (u v : Code) (k : Nat) (b d : Bool) :
    let w := u++(k,b)::v
    let a := when u
    ∃t,Arrival (trial x j w u d) (j+↑a) (24+a) .low t ∧
      a+t=age w+3060*(bound w-sum (u++(k,d)::v)) := by
  let w := u++(k,b)::v
  obtain ⟨a,s⟩ := split_run x j u ((k,b)::v)
  rw [List.cons_append] at s
  have g := changed a s d
  have e : pack w=u++(k,b)::(v++tail w) := by
    rw [pack];unfold w;rw [List.append_assoc,List.cons_append]
  have l : top j w-↑(width u)-↑(width ((k,b)::(v++tail w)))=j := by
    rw [top,e,(add _ _).1];omega
  have z : (46+shift u+shift ((k,b)::(v++tail w)))%34=24 := by
    have r := (size w).2.2
    rw [e,(add _ _).2.1,←Nat.add_assoc] at r
    exact r
  rw [l] at g
  have y : ∀i,edit (signal x j w) (top j w-↑(width u)) (1854+cost u) d i=
      trial x j w u d (i+↑(when u)) := by
    intro i
    simp only [edit,trial,put,put,whereAt,Int.add_left_inj]
    rfl
  have f := move g y
  unfold w at z
  refine ⟨_,⟨?_,f.2.1,?_⟩,timing u v k b d⟩
  · intro i p
    exact (f.1 i p).rephase (by unfold when;omega)
  have r := f.2.2
  unfold when
  omega

end Rule30.TrackSpool.Quotient.Delay

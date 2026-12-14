import Rule30.WatchHeadFeedSnapshot

/-!
Solve the synchronization congruence for every V. The resulting
subsequence has a fixed positive stride independent of all inputs.
At each visit all four upper amounts have increased and the lower
delay has gained 2944 or zero according to the full upper comparison.
-/
namespace Rule30.HeadFeed
open HeadScale (Input Panel radius seat decode)
open HeadRates (tick State)

def cycle (c : Input) (n : Nat) := (392+1792*(c.v/2))%2944+2944*n
def turn (c : Input) (n : Nat) := (stamp c (cycle c n)-736)/5888
def visitNo (c : Input) (n : Nat) := 8*turn c n+1
def time (c : Input) (n : Nat) := stamp c (cycle c n)
def stride := 62736640

variable (c : Input) (n : Nat)

theorem align :
    0<cycle c n ∧ time c n=tick (visitNo c n) := by
  have z := (positions c (cycle c n)).1
  unfold visitNo turn tick time
  unfold cycle at *
  omega

theorem increments :
    cycle c (n+1)=cycle c n+2944 ∧ time c (n+1)=time c n+stride ∧
    visitNo c (n+1)=visitNo c n+4*21310 := by
  have y := (positions c (cycle c n)).1
  have z := (positions c (cycle c (n+1))).1
  unfold time stride visitNo turn
  unfold cycle at *
  omega

theorem recurring (order : c.low≤c.high) (arm : c.k=true) :
    Capture c (run (initial c []) (time c n)) (turn c n) (cycle c n) c.equal :=
  capture order arm (align c n).1 (align c n).2

theorem counterfactual (order : c.low≤c.high) (arm : c.k=true)
    (r : Nat) (e : radius c.state c.p (visitNo c n)≤r) :
    let x := trial c false (cycle c n)
    let y := trial c true (cycle c n)
    decode x r=decode y r ∧ fifth x r=0 ∧ fifth y r=cycle c n ∧
    x (site (cycle c n))=true ∧ y (site (cycle c n))=false := by
  have a (b : Bool) := (redirected order arm (align c n).1 (align c n).2 b).read r e
  obtain ⟨l,u,f,_,p⟩ := a false
  obtain ⟨g,v,d,_,q⟩ := a true
  rw [u] at p
  rw [v] at q
  exact ⟨l.trans g.symm,f,d,p,q⟩

private theorem gain (s : State) (t : Nat) (i : HeadRates.Lane) :
    (s.visit (t+4*21310)).a i=(s.visit t).a i+(s.visit t).bits.rate i*21310 := by
  rw [(s.trajectory _).2,(s.bits.plus _ _ _).2,HeadRates.Bits.four,
    (s.trajectory t).2,(s.trajectory t).1,Nat.add_assoc]

theorem update (order : c.low≤c.high) (arm : c.k=true)
    (r : Nat) (e : radius c.state c.p (visitNo c n)≤r) :
    let x := run (initial c []) (time c n)
    let y := run x stride
    let a := decode x r
    let b := decode y (r+stride)
    (∀ i,b.a i=a.a i+a.bits.rate i*21310) ∧
    index y (r+stride)=index x r+2944 ∧
    fifth y (r+stride)=fifth x r+(if a.a 2=a.a 3 then 2944 else 0) ∧
    x (site (index x r))=decide (a.a 2≠a.a 3) ∧
    x (site (index x r))=(fifth x r==0) ∧
    y (site (index y (r+stride)))=(fifth y (r+stride)==0) := by
  have g : radius c.state c.p (visitNo c (n+1))≤r+stride := by
    rw [(increments c n).2.2]
    unfold radius seat tick stride at *
    omega
  have h := recurring c n order arm
  have p := recurring c (n+1) order arm
  obtain ⟨x₀,i,f,z,_⟩ := h.read r e
  obtain ⟨y₀,j,d,w,_⟩ := p.read _ g
  have a := (h.live r e).2.2.2.1
  have b := (c.count (turn c n)).2.2.2.2
  dsimp only
  rw [←run_add,←(increments c n).2.1]
  refine ⟨?_,by rw [i,j,(increments c n).1],?_,a,z,w⟩
  · intro t
    rw [x₀,y₀]
    change (c.state.visit (visitNo c (n+1))).a t=_
    rw [(increments c n).2.2]
    exact gain _ _ _
  rw [f,d,(increments c n).1,x₀]
  by_cases eq : (c.state.visit (8*turn c n+1)).a 2=(c.state.visit (8*turn c n+1)).a 3
  · rw [if_pos eq,←b,decide_eq_true eq];rfl
  rw [if_neg eq,←b,decide_eq_false eq];rfl

end Rule30.HeadFeed

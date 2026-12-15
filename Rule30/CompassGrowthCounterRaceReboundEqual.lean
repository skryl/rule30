import Rule30.CompassGrowthCounterRaceReboundCut

/-!
For two rows representing the same registers, PC and reader
site, the orders and entire future reader trajectories agree.
The register values here are used only to prove uniqueness.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

def expected (s : State) (j : Int) : Order :=
  match s.pc with
  | .enter => if 0<s.x then ⟨.drain 0,424,0⟩ else ⟨.beginY,25,0⟩
  | .drain r => if s.x=0 then
      ⟨if Cancel.Feedback.send r then .stop else .grow,1,0⟩
    else ⟨.drain (Cancel.Feedback.advance r),11,0⟩
  | .grow => ⟨.grow,1,0⟩
  | .beginY => if s.y=0 then ⟨.stop,1,0⟩ else ⟨.debit 1,268,268⟩
  | .debit r => if s.y=0 then ticket r else
      if r=2 then ⟨.credit,1,1⟩ else ⟨.debit (nextDigit r),286,286⟩
  | .credit => ⟨.debit 0,285,285⟩
  | .back => if j= -1 then ⟨.beginY,1,1⟩ else ⟨.refill,1,-1⟩
  | .refill => ⟨.back,857,-857⟩
  | .stop => ⟨.stop,1,0⟩

variable {c : State} {j j' : Int} {z z' : Row} {pc pc' : Pc} {k : Nat}

theorem At.order (a : At c j z) : issue c.pc j z=expected c j := by
  cases a with
  | start => simp [issue,expected,root,entry]
  | @drain n i y h =>
    obtain ⟨b,d⟩ := Xbits (loaded n y) h
    have e : n-i=0 ↔ i=n := by omega
    simp [issue,expected,Rebound.drain,b,d,phase,e]
    split <;> simp_all
  | @beginY m z h =>
    by_cases b : m=0 <;> simp [issue,expected,Rebound.beginY,h.first,b]
  | @debit m i z h l g =>
    have e : m-i=0 ↔ i=m := by omega
    simp [issue,expected,Rebound.debit,outPin,g.test l,e]
  | credit _ h g => simp [issue,expected,Rebound.credit,outNext,(g.paid h).1]
  | _ => rfl

private theorem sameGap (g : Follows pc j z pc' j' k)
    (a : issue pc j z=issue pc j z') (n : Nat) (h : n≤k) :
    watch (mark pc j) z n=watch (mark pc j) z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plus,plus (mark pc j) z',←ih (by omega)]
    by_cases b : n=0
    · subst n
      change act j (issue pc j z)=act j (issue pc j z')
      rw [a]
    have p := g.actual.2 n (by omega) h
    simp only [watch,tick,if_neg p]

private theorem stopped (j : Int) (z : Row) (n : Nat) :
    watch (mark .stop j) z n=mark .stop j := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [watch]
    have g : tick (mark .stop j) z=mark .stop j := by
      change pending .stop (j+0) 0 0=_
      rw [Int.add_zero];rfl
    rw [g,ih]

theorem At.equal (a : At c j z) (b : At c j z') (n : Nat) :
    watch (mark c.pc j) z n=watch (mark c.pc j) z' n := by
  induction n using Nat.strongRecOn generalizing c j z z' with
  | ind n ih =>
    by_cases h : done c
    · rw [(live _).mp h,stopped,stopped]
    have g := a.order.trans b.order.symm
    obtain ⟨t,u,p,x,_⟩ := a.advance h
    by_cases l : n≤t
    · exact sameGap p g n l
    obtain ⟨v,w,q,y,_⟩ := b.advance h
    have r := p.actual.1
    have s := q.actual.1
    have f := p.bounds.1
    obtain ⟨d,e,h⟩ := p
    obtain ⟨d',e',h'⟩ := q
    rw [g,e'] at e
    cases e
    rw [←h] at x r
    rw [←h'] at y s
    rw [show n=t+(n-t) by omega,plus,plus (mark c.pc j) z',r,s]
    exact ih _ (by omega) x y

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

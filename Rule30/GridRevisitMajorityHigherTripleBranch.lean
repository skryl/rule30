import Rule30.GridRevisitMajorityHigherTripleGate

/-!
Two ticks after the failure, the interrupted cell has unconditionally
changed the next arithmetic result at its own site. The adjacent raw
selector changes as well. Only zero distance needs an additional
guard. All observations in the main statement are on an ordinary run.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false
set_option maxHeartbeats 1000000

def station (q : Int) (a : Bool) := if a then q else q+1
def signal (a c h : Bool) := if a then h else (!h) ^^ c
def arithmetic (a c h d e : Bool) := if c then e ^^ (d && !h) ^^ a else (!e) ^^ h
def high (x : Row) (i : Int) := (x (i+1) || x (i+2))=true
def put (x : Row) (i : Int) (b : Bool) : Row := fun j => if j=i then b else x j

variable {x : Row} {p : Int} {j t : Nat} {a c h d e : Bool}

/-- The high-pair case of Grid.Wire.Head.pair. -/
theorem parity (g : high x p) :
    run x 2 p=(x (p-2) ^^ x (p-1) ^^ !x p) := by
  have f : ∀a b c d e : Bool,(d || e)=true →
      localRule (localRule a b c) (localRule b c d) (localRule c d e)=(a ^^ b ^^ !c) := by
    decide
  simp only [run,step,Int.sub_add_cancel,Int.add_sub_cancel,show p-1-1=p-2 by omega,
    show p+1+1=p+2 by omega]
  exact f _ _ _ _ _ g

theorem use (g : high x p) (b : Bool) :
    step (put x p b) (p+1)=(!b) ∧
    run (put x p b) 2 p=(run x 2 p ^^ x p ^^ b) := by
  have a : high (put x p b) p := by
    rw [high,put,put,if_neg (by omega),if_neg (by omega)]
    exact g
  rw [parity a,parity g,step,show p+1-1=p by omega,show p+1+1=p+2 by omega,localRule,
    show (put x p b (p+1) || put x p b (p+2))=true from a,
    put,put,put,if_pos rfl,if_neg (by omega),if_neg (by omega)]
  exact (by decide : ∀u v s b : Bool,(b ^^ true)=(!b) ∧
    (u ^^ v ^^ !b)=(u ^^ v ^^ !s ^^ s ^^ b)) _ _ _ _

private theorem oddHigh (g : Result x p true c h d e) : high (step (step x)) p := by
  rw [high,g.2.2.2.1,step,show p+2-1=p+1 by omega,
    g.1,g.2.1,right,localRule]
  cases c <;> simp

private theorem evenHigh (g : Result x p false c h d e)
    (b : (x (p+2) || x (p+3))=(!c))
    (guard : x (p+2)=false ∨ x (p+3)=false ∨ (x (p+4) || x (p+5))=false) :
    high (step (step x)) (p+1) := by
  have f (y : Row) (i : Int) : step y i=localRule (y (i-1)) (y i) (y (i+1)) := rfl
  rw [high,show p+1+1=p+2 by omega,show p+1+2=p+3 by omega,
    f (step x),f (step x),show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,
    show p+3-1=p+2 by omega,show p+3+1=p+4 by omega,g.1,g.2.1,step,step,
    show p+3-1=p+2 by omega,show p+3+1=p+4 by omega,
    show p+4-1=p+3 by omega,show p+4+1=p+5 by omega]
  have u : ∀a b c d e : Bool,(a || b)=(!c) → (a=false ∨ b=false ∨ (d || e)=false) →
      (localRule false c (localRule a b d) ||
        localRule c (localRule a b d) (localRule b d e))=true := by decide
  exact u _ _ _ _ _ b guard

theorem Track.highWith (g : Track x p j true h d e)
    (guard : j=0 → x (p+3)=false ∨ (x (p+4) || x (p+5))=false) :
    high (run x (j/2+2)) (station (p-↑(j/2:Nat)) (odd j)) := by
  have f : Track x p (j%2+2*(j/2)) true h d e := by rw [Nat.mod_add_div];exact g
  have b := f.advance.phase
  rw [Bool.true_xor] at b
  have u := g.compute
  cases v : odd j with
  | true =>
    rw [v] at u
    exact oddHigh u
  | false =>
    rw [v] at u
    refine evenHigh u b ?_
    by_cases z : j=0
    · subst j
      right
      simpa [run] using guard rfl
    left
    have t : 1≤j/2 := by unfold odd at v;rw [decide_eq_false_iff_not] at v;omega
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le t
    rw [Nat.add_comm] at eq
    rw [eq,run]
    have a : Track x p (j-2*m+2*m) true h d e := by
      rw [Nat.sub_add_cancel (by omega)];exact g
    have y := a.advance
    rw [show p-↑(m+1:Nat)+2=p-↑m+1 by omega,step,
      show p-↑m+1-1=p-↑m by omega,y.lead,y.side]
    rfl

theorem Track.high (g : Track x p j true h d e)
    (guard : j=0 → (x (p+4) || x (p+5))=false) :
    high (run x (j/2+2)) (station (p-↑(j/2:Nat)) (odd j)) :=
  g.highWith (fun z => .inr (guard z))

theorem Result.arithmetic (g : Result x p a c h d e)
    (l : high (step (step x)) (station p a)) :
    run (step (step x)) 2 (station p a)=Triple.arithmetic a c h d e := by
  obtain ⟨_,_,u,v,w,z⟩ := g
  rw [parity l]
  cases a with
  | false =>
    rw [station,if_neg (by decide),show p+1-2=p-1 by omega,show p+1-1=p by omega,w,u,v]
    exact (by decide : ∀c h d e : Bool,
      (nextBit false c h d e ^^ left false c h d ^^ !right false c h)=
        Triple.arithmetic false c h d e) _ _ _ _
  | true =>
    rw [if_pos rfl,step,show p-1-1=p-2 by omega,show p-1+1=p by omega,
      w,u,localRule] at z
    rw [station,if_pos rfl,w,u]
    have t : ∀c h d e q : Bool,
        (q ^^ (nextBit true c h d e || left true c h d))=(e ^^ op true c h d) →
        (q ^^ nextBit true c h d e ^^ !left true c h d)=
          Triple.arithmetic true c h d e := by decide
    exact t _ _ _ _ _ z

theorem Track.branch (g : Track x p j true h d e)
    (guard : j=0 → (x (p+4) || x (p+5))=false) :
    let m := j/2
    let i := station (p-↑m) (odd j)
    let s := signal (odd j) (odd m) h
    let out := arithmetic (odd j) (odd m) h d e
    run x (m+2) i=s ∧ run x (m+3) (i+1)=(!s) ∧ run x (m+4) i=out := by
  have a := g.high guard
  have b := g.compute.arithmetic a
  have c := g.compute
  have z : run x (j/2+2) (station (p-↑(j/2:Nat)) (odd j))=signal (odd j) (odd (j/2)) h := by
    cases v : odd j <;> rw [v] at c
    · exact c.2.2.2.1
    exact c.2.2.1
  refine ⟨z,?_,b⟩
  dsimp only
  rw [run,step,Int.add_sub_cancel,Int.add_assoc,show (1:Int)+1=2 by decide,
    localRule,z,show (_ || _)=true from a]
  simp

theorem Track.restore (g : Track x p j true true d e)
    (guard : j=0 → (x (p+4) || x (p+5))=false) :
    let m := j/2
    let i := station (p-↑m) (odd j)
    let normal := signal (odd j) (odd m) false
    let y := run x (m+2)
    y i=(!normal) ∧ step (put y i normal) (i+1)=(!run x (m+3) (i+1)) ∧
      run (put y i normal) 2 i=(!run x (m+4) i) := by
  dsimp only
  have a := g.branch guard
  have b : ∀u v : Bool,signal u v true=(!signal u v false) := by decide
  have r := use (g.high guard) (signal (odd j) (odd (j/2)) false)
  rw [r.1,r.2,a.1,a.2.1,b]
  rw [show j/2+4=j/2+2+2 by omega,run_add x (j/2+2) 2]
  exact (by decide : ∀s w : Bool,(!s)=(!s) ∧ (!s)=(!(!(!s))) ∧
    (w ^^ !s ^^ s)=(!w)) _ _

end Rule30.Grid.Revisit.Majority.Higher.Triple

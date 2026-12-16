import Rule30.DrumEastLampReader

/-! An unedited two-input stream. Literal data and control bits alternate
in the initial stock. The first slot computes a new answer. The next
slot exposes it as an unchanged physical bit, marks the control, and
changes the second record conditionally on both. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Roll (plain)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- A fixed local test for a pending bit u together with a literal bit v. -/
def report (z : Row) (m : Mode) (u v : Bool) :=
  (z 76==u) && ((sees z m false && (z 46==v)) || (sees z m true && ((!(z 46))==v)))

theorem reported (z : Row) (m : Mode) (u v : Bool) :
    report z m u v=true ↔
      z 76=u ∧ ∃f,sees z m f=true ∧ xor (z 46) f=v := by
  simp only [report,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨x,p|q⟩
    · exact ⟨x,false,p.1,by rw [Bool.xor_false,p.2]⟩
    exact ⟨x,true,q.1,by rw [Bool.xor_true,q.2]⟩
  rintro ⟨x,f,e,g⟩
  cases f
  · exact ⟨x,Or.inl ⟨e,by simpa using g⟩⟩
  exact ⟨x,Or.inr ⟨e,by simpa using g⟩⟩

theorem reports (p : Program) (a b : Bool) (tail : Row) (t : Nat) (m : Mode) (u v : Bool) :
    report (view (row p a b tail) t) m u v=true ↔
      ∃j,t=date p j ∧ (state p a b j).2=u ∧ ∃c f,(p j).1=feed m c f ∧ xor c f=v := by
  rw [reported]
  constructor
  · rintro ⟨x,f,e,g⟩
    obtain ⟨j,rfl,c,h⟩ := (classify ..).mp e
    obtain ⟨_,i,_,k,_⟩ := picture p a b tail j h
    rw [k] at x
    rw [i] at g
    exact ⟨j,rfl,x,c,f,h,g⟩
  rintro ⟨j,rfl,x,c,f,h,g⟩
  obtain ⟨e,i,_,k,_⟩ := picture p a b tail j h
  exact ⟨k.trans x,f,e,by rw [i,g]⟩

def mixedStock (m : Nat → Mode) (s : Nat → Bool) : Nat → List Nat
  | 0 => plain 225
  | j+1 =>
    let qs := mixedStock m s j
    qs++slot (scheduled (m j) qs (s j),0)

def mixed (m : Nat → Mode) (s : Nat → Bool) : Program :=
  fun j => (scheduled (m j) (mixedStock m s j) (s j),0)

theorem mixedPrior (m : Nat → Mode) (s : Nat → Bool) (j : Nat) :
    prior (mixed m s) j=mixedStock m s j := by
  induction j with
  | zero => simp [prior,mixedStock,tape]
  | succ j ih => rw [priorNext,ih,mixedStock];rfl

theorem mixedAction (m : Nat → Mode) (s : Nat → Bool) (j : Nat) :
    ∃c f,(mixed m s j).1=feed (m j) c f ∧ xor c f=s j ∧
      f=sign (prior (mixed m s) j) := by
  let f := sign (mixedStock m s j)
  refine ⟨xor (s j) f,f,rfl,?_,by rw [mixedPrior]⟩
  exact (show ∀x y : Bool,xor (xor x y) y=x by decide) _ _

theorem mixedLiteral (m : Nat → Mode) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat) :
    row (mixed m s) a b tail (-10546-12540*(j:Int))=s j := by
  obtain ⟨c,f,e,l,h⟩ := mixedAction m s j
  have z := encoded (mixed m s) a b tail j e
  rw [← h,l,point,pace _ _ (fun _ => rfl)] at z
  exact Eq.trans (congrArg _ (by omega)) z

theorem feedEqual (m n : Mode) (u w c f : Bool) :
    feed m u w=feed n c f ↔ m=n ∧ u=c ∧ w=f := by
  cases m <;> cases n <;> simp [feed]

theorem mixedReports (m : Nat → Mode) (s : Nat → Bool) (a b : Bool)
    (tail : Row) (t : Nat) (n : Mode) (u v : Bool) :
    report (view (row (mixed m s) a b tail) t) n u v=true ↔
      ∃j,t=7247+8580*j ∧ m j=n ∧ (state (mixed m s) a b j).2=u ∧ s j=v := by
  rw [reports]
  constructor
  · rintro ⟨j,d,g,c,f,e,l⟩
    obtain ⟨i,k,h,p,_⟩ := mixedAction m s j
    rw [h,feedEqual] at e
    rw [dates _ _ (fun _ => rfl)] at d
    exact ⟨j,d,e.1,g,by rw [← p,e.2.1,e.2.2,l]⟩
  rintro ⟨j,d,rfl,g,l⟩
  obtain ⟨c,f,e,p,_⟩ := mixedAction m s j
  exact ⟨j,d.trans (dates _ _ (fun _ => rfl)).symm,g,c,f,e,p.trans l⟩

def alternating (i : Nat) : Mode := if i%2=0 then .rear else .front
def interleave (d v : Nat → Bool) (i : Nat) := if i%2=0 then d (i/2) else v (i/2)
def coupled (d v : Nat → Bool) := mixed alternating (interleave d v)

/-- Abstract specification, independent of the tape compiler. -/
def trace (d v : Nat → Bool) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | j+1 =>
    let q := trace d v a b j
    let z := xor (d j) (q.1 && q.2)
    (z,xor q.2 (z && v j))

def generated (d v : Nat → Bool) (a b : Bool) (j : Nat) :=
  let q := trace d v a b j
  xor (d j) (q.1 && q.2)

variable (d v : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem admitted :
    ∃c f,(coupled d v (2*j)).1=.parity c f ∧ xor c f=d j := by
  obtain ⟨c,f,e,g,_⟩ := mixedAction alternating (interleave d v) (2*j)
  rw [alternating,if_pos (by omega)] at e
  rw [interleave,if_pos (by omega),show 2*j/2=j by omega] at g
  exact ⟨c,f,e,g⟩

theorem controlled :
    ∃c f,(coupled d v (2*j+1)).1=.controlled c f ∧ xor c f=v j := by
  obtain ⟨c,f,e,g,_⟩ := mixedAction alternating (interleave d v) (2*j+1)
  rw [alternating,if_neg (by omega)] at e
  rw [interleave,if_neg (by omega),show (2*j+1)/2=j by omega] at g
  exact ⟨c,f,e,g⟩

theorem literals :
    let x := row (coupled d v) a b tail
    x (-10546-25080*(j:Int))=d j ∧ x (-23086-25080*(j:Int))=v j := by
  have l := mixedLiteral alternating (interleave d v) a b tail (2*j)
  have r := mixedLiteral alternating (interleave d v) a b tail (2*j+1)
  rw [interleave,if_pos (by omega),show 2*j/2=j by omega] at l
  rw [interleave,if_neg (by omega),show (2*j+1)/2=j by omega] at r
  exact ⟨Eq.trans (congrArg _ (by omega)) l,Eq.trans (congrArg _ (by omega)) r⟩

theorem register : state (coupled d v) a b (2*j)=trace d v a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨c,f,e,g⟩ := admitted d v j
    obtain ⟨u,w,l,h⟩ := controlled d v j
    rw [show 2*(j+1)=2*j+1+1 by omega,state,l,effect,h,state,e,effect,g,ih,trace]

theorem written : state (coupled d v) a b (2*j+1)=
    ((trace d v a b j).2,generated d v a b j) := by
  obtain ⟨c,f,e,g⟩ := admitted d v j
  rw [state,e,effect,g,register]
  rfl

/-- The observer sees the actual answer at a single fixed offset and
can inspect the controlling input in that very same neighborhood. -/
theorem simultaneous :
    let x := row (coupled d v) a b tail
    let z := view x (15827+17160*j)
    z 76=generated d v a b j ∧ z 86=(trace d v a b j).2 ∧
      ∃f,sees z .front f=true ∧ xor (z 46) f=v j ∧
        answer z .front f=(trace d v a b (j+1)).2 := by
  obtain ⟨c,f,e,g⟩ := controlled d v j
  have h := picture (coupled d v) a b tail (2*j+1) (m:=.front) (c:=c) (f:=f) e
  have r := result (coupled d v) a b tail (2*j+1) (m:=.front) (c:=c) (f:=f) e
  have t : date (coupled d v) (2*j+1)=15827+17160*j := by
    rw [dates _ _ (fun _ => rfl)];omega
  dsimp only at h
  rw [t,written] at h
  rw [t,show 2*j+1+1=2*(j+1) by omega,register] at r
  exact ⟨h.2.2.2.1,h.2.2.2.2,f,h.1,by rw [h.2.1,g],r⟩

/-- Exact all-tick detection for either value of the answer and either
value of the control. The entire test is independent of both streams. -/
theorem coupledReports (t : Nat) (u w : Bool) :
    report (view (row (coupled d v) a b tail) t) .front u w=true ↔
      ∃j,t=15827+17160*j ∧ generated d v a b j=u ∧ v j=w := by
  rw [coupled,mixedReports]
  constructor
  · rintro ⟨i,h,m,r,l⟩
    have p : i%2≠0 := by
      intro e
      rw [alternating,if_pos e] at m
      contradiction
    rw [interleave,if_neg p] at l
    refine ⟨i/2,by omega,?_,l⟩
    have q := written d v a b (i/2)
    rw [show 2*(i/2)+1=i by omega] at q
    exact (congrArg Prod.snd q).symm.trans r
  rintro ⟨i,h,r,l⟩
  refine ⟨2*i+1,by omega,?_,?_,?_⟩
  · rw [alternating,if_neg (by omega)]
  · exact (congrArg Prod.snd (written d v a b i)).trans r
  rw [interleave,if_neg (by omega),show (2*i+1)/2=i by omega,l]

/-- A 45-site marker and a single untouched answer site suffice for
positive hits. Neither the clock nor a polarity correction is needed. -/
theorem coupledHits (t : Nat) :
    readBit (view (row (coupled d v) a b tail) t) .front 76=true ↔
      ∃j,t=15827+17160*j ∧ generated d v a b j=true := by
  rw [raw]
  constructor
  · rintro ⟨i,h,⟨c,f,e⟩,r⟩
    obtain ⟨u,w,g,_,_⟩ := mixedAction alternating (interleave d v) i
    rw [coupled,g,feedEqual] at e
    have p : i%2≠0 := by
      intro t
      have z := e.1
      rw [alternating,if_pos t] at z
      contradiction
    rw [dates _ _ (fun _ => rfl)] at h
    have y := written d v a b (i/2)
    rw [show 2*(i/2)+1=i by omega] at y
    exact ⟨i/2,by omega,(congrArg Prod.snd y).symm.trans r⟩
  rintro ⟨i,h,r⟩
  obtain ⟨c,f,e,_⟩ := controlled d v i
  exact ⟨2*i+1,by rw [dates _ _ (fun _ => rfl)];omega,⟨c,f,e⟩,
    (congrArg Prod.snd (written d v a b i)).trans r⟩

def flipAt (v : Nat → Bool) (j i : Nat) := if i=j then !(v i) else v i

/-- Change just the control stream's j-th bit and compile both initial
rows. The next answer changes exactly when the current answer is one. -/
theorem influence :
    generated d (flipAt v j) a b j=generated d v a b j ∧
    generated d (flipAt v j) a b (j+1)=
      xor (generated d v a b (j+1)) (generated d v a b j) := by
  have pre (i : Nat) (l : i≤j) : trace d (flipAt v j) a b i=trace d v a b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [trace,trace,ih (by omega),show flipAt v j i=v i by rw [flipAt,if_neg (by omega)]]
  have q := pre j (by omega)
  constructor
  · rw [generated,generated,q]
  simp only [generated,trace,q,
    show flipAt v j j=(!(v j)) by rw [flipAt,if_pos rfl]]
  exact (show ∀d z b v : Bool,xor d (z && xor b (z && !v))=
    xor (xor d (z && xor b (z && v))) z by decide) _ _ _ _

end Rule30.DrumEast.Lamp.Stream.Reader

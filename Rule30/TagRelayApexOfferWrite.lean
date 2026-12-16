import Rule30.TagRelayApexOfferRun

/-! The low guard can be followed by a literal 0110, or by either
surviving high after one erasure. Arbitrary east changes are allowed
at every poll. Without that guard there is a literal collision. -/
namespace Rule30.TagRelay.Apex.Offer
open HiddenTile.Holly.Home.Sixteen (Ready)
open Eye (phase)
open Rule30.Packet (Has)
open HiddenTile.Fir (view)

def suffix (f : Row → Row) := ∀x j,j<84 → f x j=x j

theorem accept {x y : Row} {b : Bool} (g : Ready x (issue y) (phase b))
    {z : Row} (h : ∀j,j<84 → z j=run x 11792 j) :
    Ready (run z 169) y (phase (b || offered z)) := by
  have a := docked g
  have q : Dock (view z 82) y b := by
    refine ⟨?_,?_,?_⟩
    · intro j l
      rw [view,h _ (by omega)]
      exact a.1 j l
    · rw [view,h _ (by decide)]
      exact a.2.1
    rw [view,h _ (by decide)]
    exact a.2.2
  have r := q.send
  have e : view (run (view z 82) 169) (-82)=run z 169 := by
    funext j
    rw [HiddenTile.Fir.view_run,view,view,show (82:Int)+(-82+j)=j by omega]
  rwa [e] at r

theorem literal {z : Row} {v : Nat} (p : Has z 85 4 v) :
    offered z = (!(z 84) && !(v.testBit 0) && (v.testBit 1 || v.testBit 2)) := by
  have a : v.testBit 0=z 85 := p 0 (by decide)
  have b : v.testBit 1=z 86 := p 1 (by decide)
  have c : v.testBit 2=z 87 := p 2 (by decide)
  rw [a,b,c]
  rfl

theorem language {z : Row} {v : Nat} (p : Has z 85 4 v) (l : v<16) :
    offered z=true ↔ z 84=false ∧ v∈[2,4,6,10,12,14] := by
  rw [literal p]
  exact (by decide +kernel : ∀g : Bool,∀u : Fin 16,
    (!g && !(u.val.testBit 0) && (u.val.testBit 1 || u.val.testBit 2))=true ↔
      g=false ∧ u.val∈[2,4,6,10,12,14]) (z 84) ⟨v,l⟩

def Alterations := Nat → Row → Row
def visitRow (x : Row) (f : Alterations) : Nat → Row
  | 0 => x
  | n+1 => run (f n (run (visitRow x f n) 11792)) 169

def presented (x : Row) (f : Alterations) (n : Nat) :=
  offered (f n (run (visitRow x f n) 11792))
def held (x : Row) (f : Alterations) : Nat → Bool
  | 0 => false
  | n+1 => held x f n || presented x f n

theorem written {x : Row} (g : Armed x false) (f : Alterations)
    (u : ∀k,suffix (f k)) (n : Nat) : Armed (visitRow x f n) (held x f n) := by
  induction n with
  | zero => exact g
  | succ n ih => exact accept ih.ready (u n _)

theorem receipt {x : Row} (g : Armed x false) (f : Alterations)
    (u : ∀k,suffix (f k)) (n : Nat) :
    run (visitRow x f n) 2115 sensor=false ↔ ∃k,k<n ∧ presented x f k=true := by
  have a : held x f n=true ↔ ∃k,k<n ∧ presented x f k=true := by
    induction n with
    | zero => simp [held]
    | succ n ih =>
      rw [held,Bool.or_eq_true,ih]
      constructor
      · rintro (⟨k,l,h⟩|h)
        · exact ⟨k,by omega,h⟩
        exact ⟨n,by omega,h⟩
      rintro ⟨k,l,h⟩
      by_cases b : k=n
      · exact .inr (b ▸ h)
      exact .inl ⟨k,by omega,h⟩
  rw [←a,(written g f u n).hears (by decide)]
  cases held x f n <;> decide +kernel

/-- A right ray formed from one four-cell word, on a shared west.
The first bit is at j. -/
def repeatWord (x : Row) (j : Int) (v : Nat) : Row := fun q =>
  if q<j then x q else v.testBit ((q-j).toNat%4)

theorem starts (x : Row) (j : Int) (v : Nat) : Has (repeatWord x j v) j 4 v := by
  intro k h
  rw [repeatWord,if_neg (by omega),show (j+↑k-j).toNat%4=k by omega]

private theorem interior (r : Nat) :
    let fn := fun v : Nat => localRule (v.testBit (r%4)) (v.testBit ((r+1)%4))
      (v.testBit ((r+2)%4))
    fn 6=fn 1 := by
  have e := (by decide +kernel : ∀a : Fin 4,
    let fn := fun v : Nat => localRule (v.testBit a.val) (v.testBit ((a.val+1)%4))
      (v.testBit ((a.val+2)%4))
    fn 6=fn 1) ⟨r%4,by omega⟩
  dsimp only at *
  rwa [show (r+1)%4=(r%4+1)%4 by omega,show (r+2)%4=(r%4+2)%4 by omega]

theorem collision {x : Row} {j : Int} (h : x (j-1)=true) :
    step (repeatWord x j 6)=step (repeatWord x j 1) := by
  funext q
  by_cases a : q<j-1
  · simp only [step,repeatWord,if_pos (show q-1<j by omega),if_pos (show q<j by omega),
      if_pos (show q+1<j by omega)]
  by_cases b : q=j-1
  · subst q
    simp [step,repeatWord,h,localRule,show j-1<j by omega,show j-1-1<j by omega]
  by_cases c : q=j
  · subst q
    rw [step,step,repeatWord,repeatWord,repeatWord,repeatWord,repeatWord,repeatWord,
      if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      if_neg (by omega),if_neg (by omega),h,show (j-j).toNat=0 by omega,
      show (j+1-j).toNat=1 by omega]
    decide
  simp only [step,repeatWord,if_neg (show ¬q-1<j by omega),if_neg (show ¬q<j by omega),
    if_neg (show ¬q+1<j by omega),show (q-j).toNat=(q-1-j).toNat+1 by omega,
    show (q+1-j).toNat=(q-1-j).toNat+2 by omega]
  exact interior _

theorem indistinguishable {x : Row} {j : Int} (h : x (j-1)=true) (n : Nat) :
    run (repeatWord x j 6) (1+n)=run (repeatWord x j 1) (1+n) := by
  rw [run_add,run_add,show run (repeatWord x j 6) 1=run (repeatWord x j 1) 1 from collision h]

end Rule30.TagRelay.Apex.Offer

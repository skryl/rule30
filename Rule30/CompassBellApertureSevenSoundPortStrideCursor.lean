import Rule30.CompassBellApertureSevenSoundPortStrideLoad

/-! The passive cursor never supplies a bit. Its next position and
time use only the current row in a fixed window around the head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

structure Cursor where
  t : Nat
  b : Int

def Cursor.next (r : Cursor) (x : Row) : Cursor :=
  let y := run x r.t
  if empty y r.b then r else ⟨r.t+ticks y r.b,move y r.b⟩

def walk (x : Row) (r : Cursor) : Nat → Cursor
  | 0 => r
  | i+1 => (walk x r i).next x

def scan (m n : Nat) (a : Bool) := walk (install m n a) ⟨255,entrance m n⟩
def source (m : Nat) (a : Bool) := iterateSource CTS.next (whole m a)
def pairTime (i : Nat) := 255+1677*i
def readTime (i : Nat) := 227+1677*i

variable {x : Row} {b : Int} {a : Bool} {m n k t : Nat} {c : CTS.Config program}

theorem sourceNext (c : CTS.Config program) (i : Nat) :
    iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    rw [iterateSource]
    exact ih _

theorem follow (x : Row) (r : Cursor) (h : Running c (run x r.t) r.b) (i : Nat) :
    Running (iterateSource CTS.next c i) (run x (walk x r i).t) (walk x r i).b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [sourceNext,walk,Cursor.next]
    split
    next e =>
      have l := ih.correct.halted.mp e
      rw [CTS.halted] at l
      rw [CTS.next,l]
      exact ih
    next e =>
      rw [run_add]
      exact (ih.advance (fun f=>e (ih.correct.halted.mpr f))).2.1

theorem simulation (m n : Nat) (a : Bool) (i : Nat) :
    let r := scan m n a i
    Correct (run (install m n a) r.t) r.b (source m a i) :=
  (follow (install m n a) ⟨255,entrance m n⟩ (initial m n a) i).correct

theorem nextPair (h : Frame (run x t) b false (k+1) a) :
    Cursor.next ⟨t,b⟩ x=⟨t+1649,b+533⟩ := by
  simp only [Cursor.next,ticks,move,h.lead.o,h.lead.r,h.lead.e];rfl

theorem nextZero (h : Frame (run x t) b true k a) (g : 0<k ∨ a=false) :
    Cursor.next ⟨t,b⟩ x=⟨t+28,b⟩ := by
  cases k
  · have e : a=false := g.resolve_left (by omega)
    subst a
    simp only [Cursor.next,ticks,move,h.center.o,h.center.r,h.center.e];rfl
  simp only [Cursor.next,ticks,move,h.lead.o,h.lead.r,h.lead.e];rfl

theorem nextWrite (h : Frame (run x t) b true 0 true) :
    Cursor.next ⟨t,b⟩ x=⟨t+2,b⟩ := by
  simp only [Cursor.next,ticks,move,h.center.o,h.center.r,h.center.e];rfl

theorem nextRead (h : Frame (run x t) b false 0 true) :
    Cursor.next ⟨t,b⟩ x=⟨t+11,b⟩ := by
  simp only [Cursor.next,ticks,move,h.center.o,h.center.r,h.center.e];rfl

theorem pairAt (m n : Nat) (a : Bool) (i : Nat) (h : i≤m) (q : i<m ∨ a=false) :
    scan m n a (2*i)=⟨pairTime i,entrance m n+lane i⟩ ∧
    source m a (2*i)=whole (m-i) a ∧
    Frame (run (install m n a) (pairTime i)) (entrance m n+lane i) false (m-i) a := by
  induction i with
  | zero =>
    rw [show entrance m n+lane 0=entrance m n by simp [lane]]
    exact ⟨rfl,rfl,loaded _ _ _⟩
  | succ i ih =>
    obtain ⟨d,e,f⟩ := ih (by omega) (.inl (by omega))
    rw [show m-i=m-(i+1)+1 by omega] at f e
    have l : 0<m-(i+1) ∨ a=false := by rcases q with r|r;exact .inl (by omega);exact .inr r
    have u := f.slide
    rw [←run_add] at u
    have v := u.wait
    rw [←run_add,show pairTime i+1649+28=pairTime (i+1) by unfold pairTime;omega,
      show entrance m n+lane i+533=entrance m n+lane (i+1) by unfold lane;omega] at v
    refine ⟨?_,?_,v⟩
    · rw [show 2*(i+1)=2*i+1+1 by omega,scan,walk,walk]
      unfold scan at d
      rw [d,nextPair f,nextZero u l]
      rw [show pairTime i+1649+28=pairTime (i+1) by unfold pairTime;omega,
        show entrance m n+lane i+533=entrance m n+lane (i+1) by unfold lane;omega]
    rw [show 2*(i+1)=2*i+1+1 by omega,source,sourceNext,sourceNext]
    unfold source at e
    rw [e,pop,append]

theorem halfAt (m n : Nat) (a : Bool) (i : Nat) (h : i<m) :
    scan m n a (2*i+1)=⟨readTime (i+1),entrance m n+lane (i+1)⟩ ∧
    source m a (2*i+1)=half (m-(i+1)) a ∧
    Frame (run (install m n a) (readTime (i+1))) (entrance m n+lane (i+1))
      true (m-(i+1)) a := by
  obtain ⟨d,e,f⟩ := pairAt m n a i (by omega) (.inl h)
  rw [show m-i=m-(i+1)+1 by omega] at f e
  have u := f.slide
  have v : pairTime i+1649=readTime (i+1) := by unfold pairTime readTime;omega
  have w : entrance m n+lane i+533=entrance m n+lane (i+1) := by unfold lane;omega
  rw [←run_add,v,w] at u
  unfold scan at d
  unfold source at e
  exact ⟨by rw [scan,walk,d,nextPair f,v,w],by rw [source,sourceNext,e,pop],u⟩

theorem last (m n : Nat) (a : Bool) (h : 0<m) :
    scan m n a (2*m-1)=⟨readTime m,lane n⟩ ∧
    source m a (2*m-1)=half 0 a ∧
    Frame (run (install m n a) (readTime m)) (lane n) true 0 a := by
  have u := halfAt m n a (m-1) (by omega)
  rw [show 2*(m-1)+1=2*m-1 by omega,show m-1+1=m by omega,
    Nat.sub_self,show entrance m n+lane m=lane n by unfold entrance;omega] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride

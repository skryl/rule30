import Rule30.TrackSpoolPair

/-! Many disjoint initial intervals in a single periodic row.
Locality is proved on the actual finite set of positions touched by
the first four observations, including every padding bit. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open Window
set_option Elab.async false
set_option maxHeartbeats 1500000

def pitch : Int := 6000
def lane (z : Int) (b : Bool) := Window.input z (some b)
def place (z : Int) (w : Word) (i : Int) : Bool :=
  match w with
  | [] => Pulse.base z i
  | b::bs => if i<z+3000 then lane z b i else place (z+pitch) bs i

def agree (x r : Row) (z : Int) (d : Nat) :=
  ∀ i : Int,z-↑d≤i → i≤z+↑d → x i=r i
def Ready (x : Row) (z : Int) (w : Word) :=
  ∀ (n : Nat) (b : Bool),w[n]?=some b →
    agree x (lane (z+pitch*n) b) (z+pitch*n) 2750

theorem ready (z : Int) (w : Word) : Ready (place z w) z w := by
  induction w generalizing z with
  | nil => intro n b h;simp at h
  | cons a w ih =>
    intro n b h i l r
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst b
      simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at *
      rw [place,if_pos (by omega)]
    | succ n =>
      have e : z+pitch*↑(n+1:Nat)=z+pitch+pitch*↑n := by unfold pitch;omega
      rw [e] at l r ⊢
      rw [place,if_neg (show ¬i<z+3000 from by unfold pitch at *;omega)]
      exact ih _ n b (by simpa using h) i l r

theorem head {x : Row} {z : Int} {b : Bool} {bs : Word} (h : Ready x z (b::bs)) :
    agree x (lane z b) z 2750 := by simpa using h 0 b rfl

theorem tailReady {x : Row} {z : Int} {b : Bool} {bs : Word} (h : Ready x z (b::bs)) :
    Ready x (z+pitch) bs := by
  intro n a l
  rw [show z+pitch+pitch*↑n=z+pitch*↑(n+1:Nat) by unfold pitch;omega]
  exact h (n+1) a (by simpa using l)

theorem cone {x y : Row} {z : Int} (h : agree x y z 2750)
    (t : Nat) (i : Int) (l : z-2750+t≤i) (r : i+t≤z+2750) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

theorem within {x y : Row} {z : Int} (h : agree x y z 2750)
    (t : Nat) (l : t≤750) (j : Int) (m : z≤j) (r : j≤z+1000) :
    agree (run x t) (run y t) j 900 := by
  intro i a b
  exact cone h t i (by omega) (by omega)

variable {x y : Row} {j : Int}
theorem localX (h : agree x y j 900) : xSites x j=xSites y j := by
  rw [xSites,xSites,h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega)]

theorem localY (h : agree x y j 900) : ySites x j=ySites y j := by
  rw [ySites,ySites,h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]

theorem localMoreX (h : agree x y j 900) : extraX x j=extraX y j := by
  rw [extraX,extraX,h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega),h _ (by omega) (by omega)]

theorem localMoreY (h : agree x y j 900) : extraY x j=extraY y j := by
  rw [extraY,extraY,h _ (by omega) (by omega),h _ (by omega) (by omega),
    h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]

theorem localPad (h : agree x y j 900) (i : Nat) (l : i≤47) :
    fill x j i=fill y j i ∧ spare x j i=spare y j i := by
  unfold spare fill pad
  exact ⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩

theorem copyHeadX (h : agree x y j 900) (n : Nat) (w : Window.X) :
    xHead (fill x j) n w=xHead (fill y j) n w := by
  have p (i : Nat) (l : i≤47) := (localPad h i l).1
  rcases w with ⟨_,_,_,_,_,_⟩
  simp (disch:=decide) only [xHead,p]

theorem copyHeadY (h : agree x y j 900) (c : Bool) (w : Window.Y) :
    yHead (fill x j) c w=yHead (fill y j) c w ∧
    yHead (spare x j) c w=yHead (spare y j) c w := by
  have p (i : Nat) (l : i≤47) := (localPad h i l).1
  have q (i : Nat) (l : i≤47) := (localPad h i l).2
  rcases w with ⟨_,_,_,_,_⟩
  simp (disch:=decide) only [yHead,p,q,and_self]

theorem copyMoreX (h : agree x y j 900) (w : Bool × Bool × Bool × Bool) :
    pair1 (spare x j) w=pair1 (spare y j) w ∧ pair2 (spare x j) w=pair2 (spare y j) w := by
  have q (i : Nat) (l : i≤47) := (localPad h i l).2
  rcases w with ⟨_,_,_,_⟩
  simp (disch:=decide) only [pair1,pair2,q,and_self]

theorem xLocal (h : agree x y j 900) (n : Nat) (l : n≤3) :
    xTape x j n=xTape y j n := by
  have p := copyMoreX h (extraX y j)
  simp only [xTape,readX,show min n 1-1=0 by omega,show n-3=0 by omega,
    show ∀ x j,Window.tail x j false 0=[] from fun _ _ => rfl,
    localMoreX h,localX h,copyHeadX h,p.1,p.2]

theorem yLocal (h : agree x y j 900) (n : Nat) (l : n≤1) :
    yTape x j n=yTape y j n := by
  simp only [yTape,readY,show n-1=0 by omega,
    show ∀ x j,Window.tail x j true 0=[] from fun _ _ => rfl,
    localMoreY h,localY h,h (j+299) (by omega) (by omega),
    (copyHeadY h (y (j+299)) (ySites y j)).1,(copyHeadY h true (extraY y j)).2]

theorem sampleLocal {z : Int} (h : agree x y z 2750)
    (k : Nat) (v : Bool) (l : 2*k+v.toNat≤4) :
    sample x z k v=sample y z k v := by
  cases v
  · simp only [Bool.toNat_false] at l
    simp only [sample,Bool.false_eq_true,↓reduceIte]
    apply xLocal (within h _ (by unfold ticks;simp;omega) _ (by unfold focus;omega)
      (by unfold focus;omega))
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl <;> decide
  simp only [Bool.toNat_true] at l
  simp only [sample,↓reduceIte]
  apply yLocal (within h _ (by unfold ticks;simp;omega) _ (by unfold focus;omega)
    (by unfold focus;omega))
  rcases show k=0 ∨ k=1 by omega with rfl|rfl <;> decide

end Rule30.TrackSpool.Lanes

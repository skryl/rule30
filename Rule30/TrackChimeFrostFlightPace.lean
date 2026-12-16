import Rule30.TrackChimeFrostFlightReader

/-! An alternative to the raw moving-band comparison. A single
signed position moves by zero or one each tick. Its turns are
controlled by the raw flights reaching the moving tail. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)

inductive stride (v : Int) (a : Nat) (x : Int) : Nat → Int → Prop
  | stay : stride v a x a x
  | step {b y} : stride v a x b y → stride v a x (b+1) (y+v)

theorem distance (v : Int) (a b : Nat) (x y : Int) :
    stride v a x b y ↔ a≤b ∧ y=x+(↑b-↑a)*v := by
  constructor
  · intro g
    induction g with
    | stay => simp
    | @step b y _ ih =>
      rw [ih.2,show (↑(b+1:Nat):Int)-↑a=↑b-↑a+1 by omega,Int.add_mul,Int.one_mul,Int.add_assoc]
      exact ⟨by omega,rfl⟩
  rintro ⟨l,rfl⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  induction m with
  | zero => simp;exact .stay
  | succ m ih =>
    rw [show (↑(a+(m+1):Nat):Int)-↑a=↑(a+m:Nat)-↑a+1 by omega,Int.add_mul,Int.one_mul,←Int.add_assoc]
    exact .step (ih (by omega))

inductive waitFor (x : Row) (t a : Nat) : Nat → Nat → Prop
  | initial : waitFor x t a 0 a
  | next {k b c} : waitFor x t a k b → nextVisit x t b c → waitFor x t a (k+1) c

theorem waitUnique {x : Row} {t a k b c : Nat} (g : waitFor x t a k b) (h : waitFor x t a k c) :
    b=c := by
  induction g generalizing c with
  | initial => cases h;rfl
  | next _ e ih =>
    cases h with
    | next f h => rw [←ih f] at h;exact uniqueVisit e h

theorem clocked (w : Word) (r a h : Nat) (z : flightTo (seed w) a (depth r)) :
    waitFor (seed w) (depth r) a h (a+h*2^r) ∧ flightTo (seed w) (a+h*2^r) (depth r) := by
  induction h with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact ⟨.initial,z⟩
  | succ h ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    have g := nextAt _ _ _ ih.2
    exact ⟨.next ih.1 g,g.2.1⟩

def pace (x : Row) (t n k m : Nat) :=
  (k=0 ∧ n=m) ∨
  ∃h a b c z y,0<h ∧ k=2*h+1 ∧ nextVisit x t n a ∧ nextVisit x t a b ∧ waitFor x t b h c ∧
    stride 1 n 0 a z ∧ stride (-1) b z c y ∧ y<0 ∧ stride 1 c y m 0

theorem paceUnique {x : Row} {t n k m u : Nat} (g : pace x t n k m) (q : pace x t n k u) :
    m=u := by
  rcases g with ⟨_,e⟩|⟨h,a,b,c,z,y,l,j,p,r,w,f,s,_,i⟩
  · rcases q with ⟨_,v⟩|⟨_,_,_,_,_,_,_,_,_⟩ <;> omega
  rcases q with ⟨_,_⟩|⟨d,e,o,v,_,_,_,_,u1,u2,a1,b1,c1,_,d1⟩
  · omega
  have g := uniqueVisit p u1
  subst e
  have g := uniqueVisit r u2
  subst o
  rw [show d=h by omega] at a1
  have g := waitUnique w a1
  subst v
  simp only [distance,Int.mul_one,Int.mul_neg,Int.zero_add] at f s i b1 c1 d1
  omega

theorem digitGap (v : Word) (g : v≠[]) : 1+Snap.pack v<8^v.length := by
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil g
  have := Snap.within u
  rw [Snap.pack,List.length_cons,Nat.pow_succ]
  cases b <;> simp [Snap.letter] <;> omega

theorem digits (v : Word) : Snap.pack v=0 ∨ ∃h,0<h ∧ Snap.pack v=2*h+1 := by
  cases v with
  | nil => exact .inl rfl
  | cons b v =>
    refine .inr ⟨Snap.pack (b::v)/2,?_⟩
    rw [Snap.pack]
    cases b <;> simp [Snap.letter] <;> omega

end Rule30.TrackChime.Frost.Flight

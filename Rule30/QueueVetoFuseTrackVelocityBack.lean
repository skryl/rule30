import Rule30.QueueVetoFuseTrackVelocity

/-! A literal backward check, with an input pair selected from
the actual preceding row. Every earlier bit is then forced. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false

def Suffix (x : Row) (a : Int) (n w : Nat) :=
  ∀ j : Nat,j<n → x (a-↑j)=w.testBit j

def Fits (x : Row) (a : Int) (y : Record) :=
  Base x a y.p ∧ Suffix x (a+↑y.n-1) y.n y.u

def pair (x : Row) (r : Int) := (x r).toNat+2*(x (r-1)).toNat

variable {x : Row} {s r : Int} {n z w : Nat} {y b : Record}

theorem short (x : Row) (r : Int) : pair x r<4 := by
  unfold pair
  cases x r <;> cases x (r-1) <;> decide

theorem matchBack (h : Suffix (step x) (r-1) n w)
    (e : z%4=pair x r) (g : drive z%2^n=w%2^n) : Suffix x r (n+2) z := by
  intro i l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : i<2
    · change z%2^2=pair x r at e
      have v := congrArg (fun t : Nat => t.testBit i) e
      dsimp only at v
      rw [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and] at v
      rw [v,pair]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [Int.natCast_zero,Int.sub_zero]
        cases x r <;> cases x (r-1) <;> decide
      rw [Int.natCast_one]
      cases x r <;> cases x (r-1) <;> decide
    obtain ⟨j,rfl⟩ : ∃ j,i=j+2 := ⟨i-2,by omega⟩
    have p := congrArg (fun t : Nat => t.testBit j) g
    dsimp only at p
    have u : j<n := by omega
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true u,
      Bool.true_and,Bool.true_and,eval,←h _ u,step,
      show r-1-↑j-1=r-↑(j+2:Nat) by omega,show r-1-↑j+1=r-↑j by omega,
      show r-1-↑j=r-↑(j+1:Nat) by omega,
      ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)] at p
    exact (show ∀ a b c d : Bool,localRule a b c=localRule d b c → d=a by decide)
      _ _ _ _ p

theorem Fits.full (h : Fits x s y) :
    Suffix x (s+↑y.n-1) (y.n+31) (output y) := by
  intro j l
  by_cases e : j<y.n
  · rw [output,left e,h.2 _ e]
  rw [output,right (by omega),read _ _ (by omega),h.1 _ (by omega)]
  congr 1
  omega

theorem Fits.previous (h : Fits (step x) s y)
    (g : Legal y b (pair x (s+↑y.n))) : Fits x (s+1-↑(shift y b)) b := by
  obtain ⟨d,f,l,_,e,v⟩ := g
  have z := matchBack (r:=s+↑y.n) h.full e v
  constructor
  · intro i u
    by_cases a : i<s-32
    · rw [Back.prior h.1 _ a]
      exact same (by omega)
    let j := (s+↑y.n-i).toNat
    have m : s+↑y.n-↑j=i := by unfold j;omega
    have w := z j (by omega)
    rw [m,input,right (by omega),right (by omega),read _ _ (by omega)] at w
    rw [w];congr 1;omega
  intro j u
  have w := z (y.n+shift y b-b.n+j) (by omega)
  rw [input,right (by omega),left (by omega),
    show y.n+shift y b-b.n+j-(y.n+shift y b-b.n)=j by omega] at w
  rw [←w];congr 1;omega

theorem Fits.edge (h : Fits x s y) (l : Valid y) : History.Edge x s y.p := by
  have n := l.2.1
  have e := h.2 (y.n-1) (by omega)
  rw [show s+↑y.n-1-↑(y.n-1:Nat)=s by omega] at e
  exact ⟨h.1,e ▸ l.2.2.2.2.1⟩

theorem Fits.exactSite {q a : Int} (h : Fits x s y) (l : Valid y)
    (f : History.Spot x q a) : s=a := by
  have u := Phase.agree h.1 f.1
  apply Int.le_antisymm
  · apply Int.le_of_not_gt
    intro e
    exact f.2 ((h.1 a (by omega)).trans (same (by omega)))
  apply Int.le_of_not_gt
  intro e
  exact (h.edge l).2 ((f.1 s (by omega)).trans (same (by omega)))

end Rule30.QueueVeto.FuseTrack.Velocity

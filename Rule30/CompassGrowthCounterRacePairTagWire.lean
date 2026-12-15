import Rule30.CompassGrowthCounterRacePairTagColumn

/-!
Raise one cell in the original terminating seed. The resulting
eastern boundary is a Flare front, despite a second front still
farther east. It reaches the protected pair before the other one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Queue.Flare (bit Wave)
open Stop (detector)

def wire (n : Nat) := head (n+1)+1
def upperWire (n : Nat) := Growth.replace (upper (n+2)) (wire n) true
def switched (n : Nat) := Growth.replace (board n (some false)) (wire n) true
def seed (n : Nat) (k : Kind) := if k=some true then switched n else board n k

variable {t n : Nat} {j : Int}

theorem single (n : Nat) :
    seed n (some false) (wire n)=false ∧ seed n (some true) (wire n)=true ∧
    ∀j,j≠wire n → seed n (some true) j=seed n (some false) j := by
  simp only [seed,Option.some.injEq, Bool.false_eq_true, if_false, if_true]
  refine ⟨?_,by rw [switched,Growth.replace,if_pos rfl],fun _ h => by rw [switched,Growth.replace,if_neg h]⟩
  simp only [board,west,east]
  rw [Cancel.seed,if_neg (by unfold wire head;omega),upper,if_pos (by unfold wire head;omega),
    ether,Queue.Flare.same (j:=26) (by unfold wire head;omega)]
  decide

theorem exact_upper (n : Nat) (j : Int) (h : j<head (n+1)) : upperWire n j=ether j := by
  rw [upperWire,Growth.replace,if_neg (by unfold wire;omega),upper,if_pos (by unfold head at *;omega)]

theorem launched (n : Nat) :
    Wave (upperWire n) (Queue.Flare.site (11*(n+1)+1)) 18 := by
  have g (j : Int) (h : j<head (n+1)+5) : upperWire n j=upper (n+1) j := by
    by_cases v : j<head (n+1)
    · rw [exact_upper _ _ v,upper,if_pos v]
    rw [upperWire,Growth.replace,upper,if_pos (show j<head (n+2) by unfold head at *;omega),ether,upper,if_neg v]
    rcases show j=head (n+1) ∨ j=head (n+1)+1 ∨ j=head (n+1)+2 ∨
        j=head (n+1)+3 ∨ j=head (n+1)+4 by omega with rfl|rfl|rfl|rfl|rfl
    · rw [if_neg (by unfold wire;omega),Queue.Flare.same (j:=25) (by unfold head;omega),
        decide_eq_true (by omega)];decide
    · rw [wire,if_pos rfl,decide_eq_true (by omega)]
    · rw [if_neg (by unfold wire;omega),Queue.Flare.same (j:=27) (by unfold head;omega),
        decide_eq_true (by omega)];decide
    · rw [if_neg (by unfold wire;omega),Queue.Flare.same (j:=28) (by unfold head;omega),
        decide_eq_false (by omega)];decide
    rw [if_neg (by unfold wire;omega),Queue.Flare.same (j:=29) (by unfold head;omega),
      decide_eq_false (by omega)];decide
  have p := incoming (n+1)
  unfold Wave at *
  rw [show Queue.Flare.center (Queue.Flare.site (11*(n+1)+1)) 18=head (n+1) by
    unfold Queue.Flare.center Queue.Flare.site head;omega] at p ⊢
  refine ⟨fun i e => (g i (by omega)).trans (p.1 i e),?_⟩
  rw [Center.words_equal (y:=upper (n+1)) (fun _ e => g _ (by omega))]
  exact p.2

theorem free (h : Cancel.right n+↑t<j) :
    run (switched n) t j=run (upperWire n) t j := by
  apply light_cone
  intro k l _
  rw [switched,upperWire,Growth.replace,Growth.replace]
  by_cases p : k=wire n
  · rw [if_pos p,if_pos p]
  rw [if_neg p,if_neg p]
  exact Cancel.ahead n (n+1) 0 (j:=k) (by omega)

theorem ahead_wire (h : Cancel.right n+↑t<j) (u : j<head (n+1)-↑(t/2)) :
    run (switched n) t j=run ether t j := by
  have a := ((launched n).run t).1
  rw [free h,a _ (by unfold Queue.Flare.center Queue.Flare.site;unfold head at u;omega),periodic]
  apply Queue.Flare.same
  unfold Queue.Flare.phase Queue.Flare.center Queue.Flare.site
  omega

theorem low_wire (h : t≤meet n) (p : j≤11) :
    run (switched n) t j=run (board n (some false)) t j := by
  induction t generalizing j with
  | zero => exact if_neg (by unfold wire head;omega)
  | succ t ih =>
    by_cases l : Cancel.right n+↑(t+1:Nat)<j
    · rw [ahead_wire l (by unfold head;unfold meet Cancel.base at h;omega),
        ahead (k:=some false) (n:=n) l (by simp only [east,head];unfold meet Cancel.base at h;omega)]
    have q : j≤6 := by unfold Cancel.right at l;omega
    rw [run,run,step,step,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]

theorem east_wire (n : Nat) :
    let z := run (switched n) (Cancel.base n+2)
    z 11=false ∧ z 12=false ∧ z 13=false ∧ z 14=true := by
  have h := ((launched n).run (Cancel.base n+2)).2
  rw [show (18+(Cancel.base n+2))%26=20 by unfold Cancel.base;omega,
    show Queue.Flare.center (Queue.Flare.site (11*(n+1)+1)) (18+(Cancel.base n+2))=12 by
      unfold Queue.Flare.center Queue.Flare.site Cancel.base;omega] at h
  have m : ∀v : Fin 32,(Queue.Flare.flight 20).testBit v.val=true →
      v.val.testBit 0=false ∧ v.val.testBit 1=false ∧ v.val.testBit 2=true := by decide +kernel
  have f := m ⟨Center.Reverse.word _ _ 5,Center.Reverse.short ..⟩ h
  dsimp only at f ⊢
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at f
  rw [ahead_wire (by unfold Cancel.right meet;omega) (by unfold head Cancel.base;omega),
    periodic,Queue.Flare.same (j:=101) (by unfold Cancel.base;omega),
    free (by unfold Cancel.right meet;omega),free (by unfold Cancel.right meet;omega),
    free (by unfold Cancel.right meet;omega)]
  exact ⟨by decide,f⟩

theorem joined (n : Nat) : Cancel.stable (run (switched n) (meet n)) := by
  apply Cancel.accept
  intro i e
  by_cases h : i≤11
  · rw [low_wire (Nat.le_refl _) h]
    have d := Cancel.common (Nat.le_succ n) i e
    rw [Cancel.port,if_neg (by omega : i≠13)] at d ⊢
    exact d
  obtain ⟨a,b,c,d⟩ := east_wire n
  rcases show i=12 ∨ i=13 by omega with rfl|rfl
  · rw [show meet n=Cancel.base n+2+1 by rfl,run,step,
      show (12:Int)-1=11 by decide,show (12:Int)+1=13 by decide,a,b,c];decide
  rw [show meet n=Cancel.base n+2+1 by rfl,run,step,
    show (13:Int)-1=12 by decide,show (13:Int)+1=14 by decide,b,c,d];decide

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

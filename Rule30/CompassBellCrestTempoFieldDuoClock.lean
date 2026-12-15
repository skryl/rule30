import Rule30.CompassBellCrestTempoFieldDuoBeat

/-! The same board, with no further edits, is a Fast.Queue clock.
Both operand cells are the rightmost changing rays found by the
Queue tap search. The parser retains the input-dependent epoch E. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Ruler (frame)
open Fast (Clock)

variable (a b : Bool) (n : Nat)

def tape := a::b::List.replicate n false

theorem above (i : Int) (l : edge≤i) : board a b n i=rail n i := by
  rw [board,if_neg (by unfold edge low at l;omega),if_neg (by omega)]

theorem phaseOne (i : Int) (l : edge≤i) :
    frame (board a b n) 1 i=(rail n i ^^ decide (i<stopAt n)) := by
  rw [Rule30.HiddenTile.advance _ 0,Ruler.origin,above _ _ _ i l,above _ _ _ _ (by omega),
      above _ _ _ _ (by omega),localRule]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [rail,stopAt,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem everyOther (i : Int) (l : edge≤i) :
    frame (board a b n) 2 i=board a b n i := by
  rw [Rule30.HiddenTile.advance _ 1,phaseOne _ _ _ i l,phaseOne _ _ _ _ (by omega),
      phaseOne _ _ _ _ (by omega),above _ _ _ _ l,localRule]
  have u : ((rail n (i+1) ^^ decide (i+1<stopAt n)) ||
      (rail n (i+2) ^^ decide (i+2<stopAt n)))=decide (i<stopAt n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,show ∀p q:Bool,(p ^^ q)=true ↔ (p=true ∧ q=false) ∨ (p=false ∧ q=true) by decide,rail,stopAt,decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  rw [u]
  cases rail n i <;> cases decide (i<stopAt n) <;> rfl

def clock : Clock where
  x := board a b n
  d := edge
  P := 2
  E := launch 0 (tape a b n)
  H := everyOther a b n
  B j := (edge-inspect (site 0) (2^(1+j))).toNat
  L j := by
    have s := interior (site 0) (2^(1+j))
    have l : site 0≤edge := by decide
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show edge-↑(edge-inspect (site 0) (2^(1+j))).toNat=inspect (site 0) (2^(1+j))
        by omega]
    exact (base a b n).changed _

theorem probe (d i : Nat) (u : d≤32) (v : i<7) :
    frame (board a b n) d (low+↑i)=(Rule30.HiddenTile.Pace.roll (bits a b) d).testBit (12+i) := by
  have h := rolled (prepared a b n).2 d (12+i) (by unfold width;omega)
  rw [frame,show low+↑i+↑d=place 20+↑d+↑(12+i:Nat) by unfold low;omega]
  exact h

def read (d i : Nat) := (Rule30.HiddenTile.Pace.roll (bits a b) d).testBit (12+i)

set_option maxHeartbeats 3000000 in
theorem check :
    read a b 4 5≠a ∧ read a b 4 6=read a b 0 6 ∧
    read a b 32 0≠b ∧ (∀i : Fin 6,read a b 32 (i.val+1)=read a b 0 (i.val+1)) ∧
    read a b (delay a) 0=b := by
  cases a <;> cases b <;> decide +kernel

theorem rays : board a b n high=a ∧ board a b n low=b ∧
    run (board a b n) (delay a) (low+↑(delay a))=b := by
  have u := probe a b n 0 5 (by decide) (by decide)
  have v := probe a b n 0 0 (by decide) (by decide)
  rw [Ruler.origin,show low+↑(5:Nat)=high by unfold low high;omega] at u
  rw [Ruler.origin,Int.natCast_zero,Int.add_zero] at v
  have w := probe a b n (delay a) 0 (by cases a <;> decide) (by decide)
  rw [frame,Int.natCast_zero,Int.add_zero] at w
  exact ⟨u.trans (cells a b).2.1,v.trans (cells a b).1,w.trans (check a b).2.2.2.2⟩

theorem locate (q : Clock) (j : Nat) (r : Int) (u : q.row (2^j) r≠q.x r)
    (v : ∀i,r<i → i<q.d → q.row (2^j) i=q.x i) : q.tap j=r := by
  have g := q.change j
  rcases Int.lt_trichotomy (q.tap j) r with h|h|h
  · exact False.elim (u (g.2 _ h))
  · exact h
  apply False.elim
  apply g.1
  by_cases w : q.tap j<q.d
  · exact v _ h w
  exact q.fixed _ _ (by omega)

theorem taps : (clock a b n).tap 1=high ∧ (clock a b n).tap 4=low := by
  obtain ⟨u,v,w,z,_⟩ := check a b
  obtain ⟨l,r,_⟩ := rays a b n
  constructor
  · apply locate
    · change frame (board a b n) 4 high≠board a b n high
      rw [l,show high=low+↑(5:Nat) by unfold low high;omega,probe _ _ _ _ _ (by decide) (by decide)]
      exact u
    intro i hi he
    change i<edge at he
    change frame (board a b n) 4 i=board a b n i
    rw [show i=low+↑(6:Nat) by unfold high at hi;unfold edge low at *;omega,
        probe _ _ _ _ _ (by decide) (by decide),←Ruler.origin (board a b n),
        probe _ _ _ _ _ (by decide) (by decide)]
    exact v
  apply locate
  · change frame (board a b n) 32 low≠board a b n low
    have g := probe a b n 32 0 (by decide) (by decide)
    rw [Int.natCast_zero,Int.add_zero] at g
    rw [r,g]
    exact w
  intro i hi he
  change i<edge at he
  let j : Fin 6 := ⟨(i-low-1).toNat,by unfold edge at he;omega⟩
  change frame (board a b n) 32 i=board a b n i
  have l : j.val+1<7 := by omega
  rw [show i=low+↑(j.val+1:Nat) by unfold j;dsimp;omega,
      probe _ _ _ _ _ (by decide) l,←Ruler.origin (board a b n),probe _ _ _ _ _ (by decide) l]
  exact z j

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo

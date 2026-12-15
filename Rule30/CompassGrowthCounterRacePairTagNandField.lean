import Rule30.CompassGrowthCounterRacePairTagNandWrite

/-!
Supply the first symbol from the west independently of the second
symbol from the east. The inverse uses the first command's date and
an input bit. It neither evaluates the tag rule nor specifies an
output of the computation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Quick.Seven.Library.Steer.Back (repair restore)
open Cancel (meet)
open Queue.Flare (bit)
open Center.Reverse (word)

def field (n : Nat) (x y : Bool) :=
  let z := seed n (some y)
  if x then z else repair z (tick n) 8 (pointIn (panel n y) false)

variable {n t d k : Nat} {j : Int} {x y : Bool}

private theorem ready (n : Nat) (y : Bool) :
    run (field n false y) (tick n)=pointIn (panel n y) false ∧
    ∀t≤tick n,∀j>(8:Int)-↑(tick n)+↑t,run (field n false y) t j=run (seed n (some y)) t j := by
  have f : ∀i>(8:Int),pointIn (panel n y) false i=run (seed n (some y)) (tick n) i := by
    intro i h
    rw [pointIn,Growth.replace,if_neg (by omega)]
    rfl
  simp only [field,Bool.false_eq_true,if_false]
  exact restore f

theorem arrives (n : Nat) (x y : Bool) :
    run (field n x y) (tick n)=pointIn (panel n y) x := by
  cases x
  · exact (ready n y).1
  rw [(initial n y).same]
  rfl

theorem untouched (l : t≤tick n) (p : 8-↑(tick n)+↑t<j) :
    run (field n x y) t j=run (seed n (some y)) t j := by
  cases x
  · exact (ready n y).2 _ l _ p
  rfl

theorem edge (n : Nat) (x y : Bool) (j : Int) (h : j<beginAt n) :
    field n x y j=ether j := by
  have a : Queue.Flare.Base (run (field n x y) (tick n)) 6 (Cancel.color 9) := by
    rw [arrives]
    intro i l
    rw [pointIn,Growth.replace,if_neg (by omega),(initial n y).pure _ l]
  have w := Queue.Flare.Back.past a
  rw [w _ (by rw [tick_eq];unfold meet Cancel.base;unfold beginAt Cancel.start at h;omega),ether]
  apply Queue.Flare.same
  rw [tick_eq]
  unfold Cancel.color meet Cancel.base
  omega

theorem blank (n : Nat) (x y : Bool) (j : Int) (h : endAt n≤j) :
    field n x y j=false := by
  have f := untouched (x:=x) (y:=y) (t:=0) (n:=n) (j:=j) (by omega)
    (by rw [tick_eq];unfold meet Cancel.base;unfold endAt head at h;omega)
  exact f.trans (beyond _ _ _ h)

def strip : Nat → Nat
  | 0 => 0x5ca
  | 1 => 0x1b35
  | 2 => 0x50a
  | 3 => 0x1af5
  | 4 => 0x54a
  | 5 => 0x1ab5
  | 6 => 0x58a
  | 7 => 0x1c76
  | 8 => 0x411
  | 9 => 0x1bef
  | _ => 0x899

def cell (d k : Nat) := (strip d).testBit k

private theorem late (n : Nat) (y : Bool) (i : Nat) (l : i<6) (b : k<2) :
    run (seed n (some y)) (meet n+i) (4+↑i-↑k)=cell (6-i) k := by
  by_cases p : i=5 ∧ y=true
  · obtain ⟨rfl,rfl⟩ := p
    have a : Cancel.Held (run (run (switched n) (meet n)) 5) 8 := joined n 5
    have h := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 8).testBit v.val=true →
        v.val.testBit 3=true ∧ v.val.testBit 2=false)
      ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
    dsimp only at h
    repeat' rw [Center.word_bit _ _ (by decide)] at h
    rw [seed,if_pos rfl,run_add]
    rcases show k=0 ∨ k=1 by omega with rfl|rfl
    · exact h.1.trans (by decide)
    exact h.2.trans (by decide)
  have e : run (seed n (some y)) (meet n+i) (4+↑i-↑k)=
      run (Cancel.port true false) i (4+↑i-↑k) := by
    rw [run_add]
    apply light_cone
    intro r m u
    cases y
    · rw [seed,if_neg (by decide)]
      have g := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
      rw [decide_eq_true rfl] at g
      exact g r (by omega) (by omega)
    rw [seed,if_pos rfl]
    have h : r≤12 := by
      have e : i≠5 := fun a => p ⟨a,rfl⟩
      omega
    by_cases s : r≤11
    · rw [low_wire (Nat.le_refl _) s]
      have g := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
      rw [decide_eq_true rfl] at g
      exact g _ (by omega) (by omega)
    rw [show r=12 by omega,show meet n=Cancel.base n+2+1 by rfl,run,step]
    obtain ⟨a,b,c,_⟩ := east_wire n
    change localRule (run (switched n) (Cancel.base n+2) 11)
      (run (switched n) (Cancel.base n+2) 12) (run (switched n) (Cancel.base n+2) 13)=_
    rw [a,b,c];decide
  rw [e]
  exact (by decide +kernel : ∀r : Fin 6,∀v : Fin 2,
    run (Cancel.port true false) r.val (4+↑r.val-↑v.val)=cell (6-r.val) v.val) ⟨i,l⟩ ⟨k,b⟩

theorem boundary (y : Bool) (a : t+d=tick n) (l : 1≤d) (u : d≤10) (b : k<2) :
    run (field n false y) t (10-↑d-↑k)=cell d k := by
  rw [untouched (by omega) (by omega)]
  rw [tick_eq] at a
  by_cases p : d≤6
  · have e := late n y (6-d) (by omega) b
    rwa [show 6-(6-d)=d by omega,show meet n+(6-d)=t by omega,
      show (4:Int)+↑(6-d:Nat)-↑k=10-↑d-↑k by omega] at e
  have e : run (seed n (some y)) t (10-↑d-↑k)=
      run (Cancel.lower n) t (10-↑d-↑k) := by
    have q := Cancel.beneath (x:=n) (y:=n+1) (t:=t) (j:=10-↑d-↑k) (by omega)
      (by unfold meet Cancel.base at *;omega) (by omega)
    cases y
    · exact q
    rw [seed,if_pos rfl,low_wire (by omega) (by omega)]
    exact q
  have h := Cancel.trace n (t:=t) (d:=d-6) (by omega) (by omega) (5+k) (by omega)
  rw [show (9:Int)-↑(d-6:Nat)-↑(5+k:Nat)=10-↑d-↑k by omega] at h
  rw [e,h]
  exact (by decide +kernel : ∀r : Fin 11,6<r.val → ∀v : Fin 2,
      Cancel.cell (r.val-6) (5+v.val)=cell r.val v.val)
    ⟨d,by omega⟩ (by dsimp;omega) ⟨k,b⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

import Rule30.CompassGrowthCounterRacePairTagNandStrip

/-!
The same two detectors for all four independent inputs. The
column uses a three-bit shift register and the simultaneous
spatial event uses just four adjacent sites. Neither observer
inspects the input, the phase, or a prescribed date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Cancel (meet)
open Queue.Flare (lit)
open Stop (detector)

variable {n t : Nat} {x y : Bool} {z : Row}

theorem clear (h : t≤tick n) : ¬lit (run (field n x y) t) := by
  have a : ¬lit (run (seed n (some y)) t) := by
    rw [←Stop.fires]
    exact PairTag.silent _ _ (by rw [turn_start];unfold tick at h;omega)
  cases x
  · by_cases e : t+10<tick n
    · rw [lit,untouched h (by omega),untouched h (by omega),
        untouched h (by omega),untouched h (by omega)]
      exact a
    by_cases q : t+10=tick n
    · have j : run (field n false y) t 1=false := by
        rw [untouched h (by omega)]
        rw [tick_eq] at q
        have u : run (seed n (some y)) t 1=run (Cancel.lower n) t 1 := by
          have f := Cancel.beneath (x:=n) (y:=n+1) (t:=t) (j:=1) (by omega)
            (by unfold meet Cancel.base at *;omega) (by decide)
          cases y
          · exact f
          rw [seed,if_pos rfl,low_wire (by omega) (by decide)]
          exact f
        rw [u]
        exact (Cancel.trace n (d:=4) (t:=t) (by decide) (by omega) 4 (by decide)).trans (by decide)
      exact fun e => Bool.false_ne_true (j.symm.trans e.2.2.2)
    let d := tick n-t
    have f (j : Int) (l : -2≤j) (r : j≤1) :
        run (field n false y) t j=cell d (10-↑d-j).toNat := by
      have g := strip_read (n:=n) (t:=t) (d:=d) (k:=(10-↑d-j).toNat) y (by unfold d;omega)
        (by unfold d;omega) (by unfold d;omega) (by omega)
      rwa [show (10:Int)-↑d-↑(10-↑d-j).toNat=j by unfold d;omega] at g
    rw [lit,f _ (by decide) (by decide),f _ (by decide) (by decide),
      f _ (by decide) (by decide),f _ (by decide) (by decide)]
    exact (by decide +kernel : ∀v : Fin 10,
      ¬(cell v.val (10-↑v.val-(-2):Int).toNat=false ∧
      cell v.val (10-↑v.val-(-1):Int).toNat=false ∧
      cell v.val (10-↑v.val-0:Int).toNat=true ∧
      cell v.val (10-↑v.val-1:Int).toNat=true)) ⟨d,by unfold d;omega⟩
  exact a

theorem dark (h : t≤tick n) : ¬flash (field n false y) t := by
  have f (i : Nat) (e : i≤tick n) (u : run (field n false y) i 4=true) :
      run (seed n (some y)) i 4=true := by
    by_cases l : i+4<tick n
    · rwa [untouched e (by omega)] at u
    let d := tick n-i
    have g : d≤4 := by unfold d;omega
    have q := strip_read (n:=n) (t:=i) (d:=d) (k:=6-d) y (by unfold d;omega)
      (by omega) (by omega) (by omega)
    rw [show (10:Int)-↑d-↑(6-d:Nat)=4 by omega,u] at q
    have p := (by decide +kernel : ∀v : Fin 5,true=cell v.val (6-v.val) →
      v.val=0 ∨ v.val=1) ⟨d,by omega⟩ q
    have m : i=meet n+6 ∨ i=meet n+5 := by
      dsimp only [d] at p
      rw [tick_eq] at p e
      omega
    have w : run (seed n (some y)) i 4=clock i := by
      cases y
      · rw [seed,if_neg (by decide)]
        rcases m with rfl|rfl <;> exact late_clock _ _ (by decide)
      rw [seed,if_pos rfl]
      exact kept n i (by unfold meet Cancel.base at m;omega)
    rw [w,clock]
    rcases m with rfl|rfl
    · rw [Queue.Flare.same (j:=81) (by unfold meet Cancel.base;omega)];decide
    rw [Queue.Flare.same (j:=42) (by unfold meet Cancel.base;omega)];decide
  have p : ¬flash (seed n (some y)) t := by
    cases y
    · rw [seed,if_neg (by decide)]
      exact (long_report n).2 _ (by rw [turn_start];unfold tick at h;omega)
    exact no_flash _ _
  rintro ⟨i,rfl,a,b,c⟩
  exact p ⟨i,rfl,f _ (by omega) a,f _ (by omega) b,f _ (by omega) c⟩

theorem Gate.stop (g : Gate z y) : Queue.Flare.first (pointIn z false) 17 := by
  have e := g.arrival.alarm
  refine ⟨?_,?_⟩
  · rw [show 17=1+16 by decide,run_add]
    exact e.1
  intro i h
  cases i with
  | zero =>
    have a : Queue.Flare.Base (pointIn z false) 6 (Cancel.color 9) := by
      intro j l
      rw [pointIn,Growth.replace,if_neg (by omega),g.pure j l]
    exact a.quiet (by decide) (by decide)
  | succ i =>
    rw [Nat.add_comm,run_add]
    exact e.2 _ (by omega)

theorem Gate.flash (g : Gate z y) : reports (pointIn z false) 13 := by
  have f (t : Nat) (e : t≤12) : run (pointIn z false) (1+t) 4=sample t := by
    rw [run_add]
    exact g.arrival.column e
  refine ⟨⟨11,rfl,f 10 (by decide),f 11 (by decide),f 12 (by decide)⟩,?_⟩
  rintro t l ⟨i,rfl,a,b,c⟩
  cases i with
  | zero =>
    have p := f 0 (by decide)
    rw [show 0+1=1+0 by rfl,p] at b
    contradiction
  | succ i =>
    rw [Nat.add_comm,f _ (by omega)] at a
    rw [Nat.add_comm i 1,Nat.add_assoc,f _ (by omega)] at b
    rw [Nat.add_comm i 1,Nat.add_assoc,f _ (by omega)] at c
    exact (by decide +kernel : ∀v : Fin 10,
      ¬(sample v.val=true ∧ sample (v.val+1)=true ∧ sample (v.val+2)=true))
      ⟨i,by omega⟩ ⟨a,b,c⟩

theorem short (n : Nat) (y : Bool) :
    Queue.Flare.first (field n false y) (tick n+17) ∧ reports (field n false y) (tick n+13) := by
  have a := (initial n y).stop
  have b := (initial n y).flash
  rw [←arrives] at a b
  refine ⟨⟨by rw [run_add];exact a.1,?_⟩,?_,?_⟩
  · intro t u
    by_cases l : t≤tick n
    · exact clear l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge l)
    rw [run_add];exact a.2 _ (by omega)
  · obtain ⟨i,e,h⟩ := b.1
    refine ⟨tick n+i,by omega,?_⟩
    rw [triple,Nat.add_assoc,Nat.add_assoc,run_add _ (tick n) i,run_add _ (tick n) (i+1),
      run_add _ (tick n) (i+2)]
    exact h
  rintro t l ⟨i,rfl,u,v,w⟩
  by_cases e : i+2≤tick n
  · exact dark e ⟨_,rfl,u,v,w⟩
  by_cases q : i<tick n
  · have m : i+2=tick n+1 := by omega
    rw [m,run_add,arrives] at w
    have f : run (pointIn (panel n y) false) 1 4=sample 0 :=
      (initial n y).arrival.column (t:=0) (by decide)
    rw [f] at w
    contradiction
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  rw [Nat.add_assoc,run_add] at v w
  rw [run_add] at u
  exact b.2 (j+2) (by omega) ⟨j,rfl,u,v,w⟩

theorem delay (n : Nat) :
    Queue.Flare.first (field n true false) (tick n+28) ∧ reports (field n true false) (tick n+24) := by
  simp only [field,if_true,seed,Option.some.injEq,Bool.false_eq_true,if_false]
  rw [show tick n+28=turn n+26 by rw [turn_start];rfl,
    show tick n+24=turn n+22 by rw [turn_start];rfl]
  exact ⟨long_first n,long_report n⟩

theorem busy (n : Nat) : ¬detector.eventually (field n true true) ∧
    ∀t,¬PairTag.flash (field n true true) t :=
  ⟨no_hit n,no_flash n⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

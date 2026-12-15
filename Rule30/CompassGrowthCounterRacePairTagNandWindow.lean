import Rule30.CompassGrowthCounterRacePairTagNandCode

/-!
Two simultaneous spatial tests. One announces the empty command
one tick in advance. The other recognizes it on the command
itself. Their combination with the site-4 column is checked on
every tick, including all transient phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Cancel (meet)
open Queue.Flare (bit)
open Center.Reverse (word)

def warn (z : Row) :=
  z 5=true ∧ z 6=true ∧ z 7=true ∧ z 8=false ∧ z 9=true ∧ z 10=true

def endNow (z : Row) :=
  z 6=false ∧ z 7=true ∧ z 8=false ∧ z 9=false ∧ z 10=false ∧ z 11=false

def Safe (z : Row) := ¬warn z ∧ ¬endNow z

variable {s t n : Nat} {x y : Bool} {z : Row}

private def projection (s v : Nat) (j : Int) :=
  if j<6 then bit (Cancel.color s+(j-6)) else v.testBit (j-6).toNat

private theorem check (s : Nat) (l : s<11) : ∀v : Fin 512,(Cancel.limit s).testBit v.val=true →
    Safe (projection s v.val) ∧ (6≤s → s≤9 → v.val.testBit 3=true) := by
  unfold Safe warn endNow
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10
    by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem held_safe (h : Cancel.Held z s) (l : s<11) :
    Safe z ∧ (6≤s → s≤9 → z 9=true) := by
  have a (j : Int) (e : j≤11) : z j=projection s (word z 6 9) j := by
    rw [projection]
    split
    · exact h.1 _ (by omega)
    rw [Center.word_bit _ _ (by omega),show (6:Int)+↑(j-6).toNat=j by omega]
  have f := check s l ⟨word _ _ 9,Center.Reverse.short ..⟩ h.2
  dsimp only at f
  rw [Center.word_bit _ _ (by decide)] at f
  refine ⟨?_,f.2⟩
  rw [Safe,warn,endNow,a 5 (by decide),a 6 (by decide),a 7 (by decide),
    a 8 (by decide),a 9 (by decide),a 10 (by decide),a 11 (by decide)]
  exact f.1

private def clip (i : Nat) (j : Int) :=
  (Four.sweep 1 (Cancel.packed true false) i).testBit ((j+36).toNat-i)

private theorem clipped (n i : Nat) (l : i≤17) (j : Int) (a : 5≤j) (b : j≤11) :
    run (seed n (some false)) (meet n+i) j=clip i j := by
  have g := Cancel.untouched (Nat.le_refl n) (Nat.lt_succ_self n)
  rw [decide_eq_true rfl] at g
  have f : Switch.Strip (Cancel.cone true false) (-36) (Cancel.packed true false) := by
    intro v
    rw [Cancel.cone,show ((-36:Int)+↑v+36).toNat=v by omega]
  have e : run (Cancel.observed n (n+1) n) i j=run (Cancel.cone true false) i j := by
    apply light_cone
    intro k u v
    have c := (by decide +kernel : ∀r : Fin 72,(Cancel.packed true false).testBit r.val=
      Cancel.port true false (↑r.val-36)) ⟨(k+36).toNat,by omega⟩
    dsimp only at c
    rw [show (↑(k+36).toNat:Int)-36=k by omega] at c
    rw [g k (by omega) (by omega),Cancel.cone,c]
  rw [run_add]
  change run (Cancel.observed n (n+1) n) i j=_
  rw [clip,e,←f.after i,Ruler.frame]
  congr 1
  omega

theorem late_window (n i : Nat) (l : i≤17) :
    let w := run (seed n (some false)) (meet n+i)
    ¬warn w ∧ (endNow w ↔ i=17) ∧ (3≤i → i≤6 → w 9=true) := by
  dsimp only [warn,endNow]
  rw [clipped _ _ l 5 (by decide) (by decide),clipped _ _ l 6 (by decide) (by decide),
    clipped _ _ l 7 (by decide) (by decide),clipped _ _ l 8 (by decide) (by decide),
    clipped _ _ l 9 (by decide) (by decide),clipped _ _ l 10 (by decide) (by decide),
    clipped _ _ l 11 (by decide) (by decide)]
  exact (by unfold warn endNow;decide +kernel : ∀u : Fin 18,¬warn (clip u.val) ∧
    (endNow (clip u.val) ↔ u.val=17) ∧ (3≤u.val → u.val≤6 → clip u.val 9=true)) ⟨i,by omega⟩

private theorem before (n : Nat) (y : Bool) (h : t<meet n) :
    Safe (run (seed n (some y)) t) := by
  by_cases l : t+1=meet n
  · have f : run (seed n (some y)) t 8=true := by
      rw [earlier _ (by omega) (by decide) (by decide),periodic,
        Queue.Flare.same (j:=98) (by unfold meet Cancel.base at l;omega)]
      decide
    exact ⟨fun e => Bool.false_ne_true (e.2.2.2.1.symm.trans f),
      fun e => Bool.false_ne_true (e.2.2.1.symm.trans f)⟩
  let p := t%11
  have g (j : Int) (a : 5≤j) (b : j≤11) :
      run (seed n (some y)) t j=bit (12+39*↑p+j) := by
    have e : run (seed n (some y)) t j=run ether t j := by
      cases y
      · rw [seed,if_neg (by decide)]
        exact ahead (by simp only [west,Cancel.right];omega)
          (by simp only [east,head];unfold meet Cancel.base at h;omega)
      rw [seed,if_pos rfl]
      exact ahead_wire (by unfold Cancel.right;omega)
        (by unfold head;unfold meet Cancel.base at h;omega)
    rw [e,periodic]
    apply Queue.Flare.same
    unfold p
    omega
  rw [Safe,warn,endNow,g 5 (by decide) (by decide),g 6 (by decide) (by decide),
    g 7 (by decide) (by decide),g 8 (by decide) (by decide),g 9 (by decide) (by decide),
    g 10 (by decide) (by decide),g 11 (by decide) (by decide)]
  exact (by unfold Safe warn endNow;decide +kernel : ∀v : Fin 11,
    Safe (fun i => bit (12+39*↑v.val+i))) ⟨p,by unfold p;omega⟩

theorem original (n : Nat) (y : Bool) (h : t<tick n+11) :
    Safe (run (seed n (some y)) t) := by
  by_cases a : t<meet n
  · exact before n y a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  cases y
  · obtain ⟨q,r,_⟩ := late_window n i (by rw [tick_eq] at h;omega)
    exact ⟨q,fun e => by rw [tick_eq] at h;have := r.mp e;omega⟩
  rw [seed,if_pos rfl,run_add]
  exact (held_safe (joined n i) (by omega)).1

theorem early_window (h : t≤tick n) : Safe (run (field n x y) t) := by
  by_cases a : t+3<tick n
  · rw [Safe,warn,endNow,untouched h (by omega),untouched h (by omega),untouched h (by omega),
      untouched h (by omega),untouched h (by omega),untouched h (by omega),
      untouched h (by omega)]
    exact original n y (by omega)
  cases x
  · let d := tick n-t
    have f : d≤3 := by unfold d;omega
    have b : run (field n false y) t 6=false := by
      have e := strip_read (n:=n) (t:=t) (d:=d) (k:=4-d) y (by unfold d;omega)
        (by omega) (by omega) (by omega)
      rw [show (10:Int)-↑d-↑(4-d:Nat)=6 by omega] at e
      exact e.trans ((by decide +kernel : ∀v : Fin 4,cell v.val (4-v.val)=false) ⟨d,by omega⟩)
    have p : run (field n false y) t 9=true := by
      rw [untouched h (by omega)]
      rw [tick_eq] at a h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show meet n≤t by omega)
      cases y
      · exact (late_window _ _ (by omega)).2.2 (by omega) (by omega)
      rw [seed,if_pos rfl,run_add]
      exact (held_safe (joined n i) (by omega)).2 (by omega) (by omega)
    exact ⟨fun w => Bool.false_ne_true (b.symm.trans w.2.1),
      fun w => Bool.false_ne_true (w.2.2.2.1.symm.trans p)⟩
  exact original n y (by omega)

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

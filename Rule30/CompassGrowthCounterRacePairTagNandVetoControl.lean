import Rule30.CompassGrowthCounterRacePairTagNandVetoPins
import Rule30.CompassGrowthCounterRacePairTagNandVetoReverse
import Rule30.CompassGrowthCounterRacePairTagNandVetoCold

/-!
The late NAND on site 8 has a two-way physical effect. A low
admits a full recurring pair and a high removes it. Check the
fixed single-column and four-site alarms over the entire history,
including the time before the change.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Queue.Flare (lit)
open Guard (splice)
open Cancel (meet)

def original (n : Nat) (y : Bool) := run (code.row (input n true y))
def continueAt (n : Nat) (p : Pin) := splice (original n false) (tick n+p.time) (raised n p)
def finishAt (n : Nat) :=
  splice (original n true) (tick n+9) (pointIn (run (panel n true) 9) true)

def firstColumn (r : Nat → Row) (t : Nat) := high r t ∧ ∀u<t,¬high r u
def firstSpatial (r : Nat → Row) (t : Nat) := lit (r t) ∧ ∀u<t,¬lit (r u)

variable {r : Nat → Row} {t u n : Nat} {p : Pin} {z : Row}

theorem spliced (r : Nat → Row) (t j : Nat) (z : Row) :
    splice r t z (t+j)=run z j := by rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

theorem old (n : Nat) (y : Bool) (d : Nat) : original n y (tick n+d)=run (panel n y) d := by
  rw [original,encoded,run_add,arrives,(initial n y).same]

theorem hot (n : Nat) : Release (run (panel n true) 9) :=
  release (show Cancel.Held (run (panel n true) 9) 7 from (initial n true).live rfl 9) (good_front n)

theorem off (n : Nat) :
    aWord (finishAt n (tick n+11))=[] ∧
    firstColumn (finishAt n) (tick n+24) ∧ firstSpatial (finishAt n) (tick n+28) := by
  have a := hot n
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · rw [finishAt,show tick n+11=tick n+9+2 by omega,spliced]
    exact a.gone
  · obtain ⟨j,f,h⟩ := a.triple.1
    refine ⟨tick n+9+j,by omega,?_⟩
    rw [finishAt,Nat.add_assoc _ j 1,Nat.add_assoc _ j 2,
      spliced,spliced,spliced]
    exact h
  · rintro t l ⟨i,rfl,e,f,g⟩
    by_cases s : i+2<tick n+9
    · rw [finishAt,splice,if_pos (by omega),original,encoded] at e f g
      exact (busy n).2 _ ⟨_,rfl,e,f,g⟩
    have b : finishAt n (tick n+9) 4=false := by
      have h := ((initial n true).live rfl 9).1 4 (by decide)
      rw [finishAt,splice,if_neg (by omega),Nat.sub_self,run,pointIn,Growth.replace,
        if_neg (by decide),h];decide
    by_cases m : i<tick n+9
    · rcases show i+1=tick n+9 ∨ i+2=tick n+9 by omega with u|u
      · rw [u,b] at f;contradiction
      rw [u,b] at g;contradiction
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt m)
    rw [finishAt,spliced] at e
    rw [finishAt,Nat.add_assoc _ j,spliced] at f g
    exact a.triple.2 (j+2) (by omega) ⟨j,rfl,e,f,g⟩
  · rw [finishAt,show tick n+28=tick n+9+19 by omega,spliced]
    exact a.later.1
  intro u l
  by_cases b : u<tick n+9
  · rw [finishAt,splice,if_pos b,original,encoded]
    exact fun e => (busy n).1 ⟨u,(Stop.fires _).mpr e⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [finishAt,spliced];exact a.later.2 _ (by omega)

private theorem switched_clock (p : Pin) (e : meet n≤t) : continueAt n p t 4=clock t := by
  have l := p.bounds
  by_cases h : t<tick n+p.time
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [continueAt,splice,if_pos h,original,encoded]
    exact late_clock n j (by rw [tick_eq] at h;omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  have m := held_forever (l:=by omega) (latch n p).2.2.2 j
  rw [continueAt,spliced,m.1 _ (by decide),clock]
  apply Queue.Flare.same
  rw [tick_eq]
  unfold meet Cancel.base Cancel.color
  omega

theorem on (n : Nat) (p : Pin) (t : Nat) :
    ¬high (continueAt n p) t ∧ ¬lit (continueAt n p t) ∧ ¬seen (continueAt n p) t := by
  have l := p.bounds
  have e : ¬high (continueAt n p) t := by
    rintro ⟨i,rfl,f,g,h⟩
    by_cases a : i+2<tick n+p.time
    · rw [continueAt,splice,if_pos (by omega),original,encoded] at f g h
      exact (delay n).2.2 (i+2) (by omega) ⟨i,rfl,f,g,h⟩
    rw [switched_clock _ (by rw [tick_eq] at a;omega)] at f g h
    have u : triple ether i := by
      rw [triple,periodic,periodic,periodic]
      unfold clock at *
      rw [show (12:Int)+39*↑i+4=16+39*↑i by omega,
        show (12:Int)+39*↑(i+1:Nat)+4=16+39*↑(i+1:Nat) by omega,
        show (12:Int)+39*↑(i+2:Nat)+4=16+39*↑(i+2:Nat) by omega]
      exact ⟨f,g,h⟩
    have m (j : Nat) : regular ether j := by
      intro _
      rw [periodic,clock]
      congr 1
      omega
    exact rhythm (m _) (m _) (m _) u
  have q (j : Nat) : Safe (continueAt n p j) ∧ ¬lit (continueAt n p j) := by
    by_cases a : j<tick n+p.time
    · rw [continueAt,splice,if_pos a,original,encoded]
      exact ⟨Nand.original n false (by omega),(delay n).1.2 j (by omega)⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    rw [continueAt,spliced]
    have f := held_forever (l:=by omega) (latch n p).2.2.2 i
    exact ⟨(held_safe f (by omega)).1,
      fun b => (rescued n p).1 ⟨i,(Stop.fires _).mpr b⟩⟩
  refine ⟨e,(q t).2,?_⟩
  rintro (b|⟨j,_,b⟩|b)
  · exact e b
  · exact (q j).1.1 b
  exact (q t).1.2 b

theorem rearm (n : Nat) (p : Pin) (j : Nat) :
    let z := continueAt n p (tick n+11+11*j)
    Cycle z ∧ Feed z ∧ Drop z := by
  have l := p.bounds
  rw [continueAt,show tick n+11+11*j=tick n+p.time+(11-p.time+11*j) by omega,spliced]
  exact return_pair n p j

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag

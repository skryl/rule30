import Rule30.LampStopBorrowDrumLoop

/-!
A fixed 30-site detector on the ray j-t. It is silent throughout every
finite program. After completion it fires every three ticks exactly on
the true branch. This is a moving observation, not a stationary column.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
open Script (Job code ticks value)

def tagged (x : Row) (j : Int) (t : Nat) := Plate.Band (run x t) (j-t) 14 marker

def alarm (x : Row) (j : Int) (t : Nat) :=
  tagged x j t ∧ run x t (j-t)=false ∧ run x t (j+1-t)=true

theorem alarm_iff (x : Row) (j : Int) (t : Nat) :
    alarm x j t ↔ tagged x j t ∧ readAt x (j+1) t=(false,true) := by
  simp only [alarm,readAt,Prod.mk.injEq,show j+1-↑t-1=j-↑t by omega]

theorem tag_iff (x : Row) (j : Int) (t : Nat) :
    tagged x j t ↔ ∀i,i<14 → readAt x (j-1) (t+i)=target i := by
  constructor
  · intro h i l
    have e := Plate.Band.read h i (by simpa)
    rw [Nat.zero_add,show j-↑t-1=j-1-↑t by omega,later] at e
    exact e.trans (mark ⟨i,l⟩)
  intro h
  apply Plate.band
  intro i l
  have b : i<14 := by simpa using l
  rw [Nat.zero_add,show j-↑t-1=j-1-↑t by omega,later,h i b]
  exact (mark ⟨i,b⟩).symm

variable {x : Row} {j : Int} {t : Nat} {b : Bool}

theorem silent (j : Int) (x : Row) (g : Bool) (v : List Job) (t : Nat) (l : t<epoch v) :
    ¬tagged (row j x g v) j t := by
  intro tag
  have h := (tag_iff _ _ _).mp tag
  have u : t<ticks v := by
    apply Nat.lt_of_not_ge;intro p
    have e := h 0 (by decide)
    rw [Nat.add_zero,loaded,play,dif_pos l] at e
    have q : (prefixWord v)[t]'l=(false,false) := by
      simp only [prefixWord,List.getElem_append_right (show (code v).length≤t by
        rw [Script.size];omega),List.getElem_replicate]
    rw [q] at e
    contradiction
  have f : t+14≤(prefixWord v).length := by
    change t+14≤epoch v
    rw [timing];unfold guard;omega
  have e : ((prefixWord v).drop t).take 14=Plate.word 14 marker := by
    apply List.ext_getElem
    · rw [List.length_take,List.length_drop,Plate.word_length];omega
    intro i _ r
    have a : i<14 := by simpa using r
    have l : t+i<epoch v := by unfold epoch;omega
    have k := h i a
    rw [loaded,play,dif_pos l] at k
    rw [List.getElem_take,List.getElem_drop]
    exact k.trans (mark ⟨i,a⟩).symm
  apply forbidden (v:=prefixWord v) (clean v (guard v)) t (((prefixWord v).drop t).drop 14)
  exact (List.take_append_drop 14 ((prefixWord v).drop t)).symm.trans
    (congrArg (fun z => z++((prefixWord v).drop t).drop 14) e)

theorem Live.tag (h : Live x j t b) (n : Nat) :
    tagged x j (t+n) ↔ n%3=0 := by
  rw [tag_iff]
  constructor
  · intro a
    have e := a 0 (by decide)
    have f := a 1 (by decide)
    rw [Nat.add_zero,h.clock] at e
    rw [Nat.add_assoc,h.clock] at f
    have p := congrArg Prod.fst e
    have q := congrArg Prod.fst f
    simp [target] at p q
    omega
  intro l i _
  rw [Nat.add_assoc,h.clock,target,target,show (n+i)%3=i%3 by omega]

theorem Live.test (h : Live x j t b) (n : Nat) :
    alarm x j (t+n) ↔ n%3=0 ∧ b=true := by
  rw [alarm_iff,h.tag n]
  by_cases p : n%3=0
  · have e : readAt x (j+1) (t+n)=(false,b) := by
      rw [show n=3*(n/3) by omega]
      exact (h.again _).carry
    simp [e]
  simp [p]

theorem all_time (j : Int) (x : Row) (g : Bool) (v : List Job) (t : Nat) :
    alarm (row j x g v) j t ↔ epoch v≤t ∧ t%3=0 ∧ value g v=true := by
  by_cases h : t<epoch v
  · exact iff_of_false (fun a => silent j x g v t h a.1) (by omega)
  have f := (begin j x g v).test (t-epoch v)
  rw [show epoch v+(t-epoch v)=t by omega] at f
  have p := aligned v
  rw [f,show (t-epoch v)%3=t%3 by omega]
  simp [show epoch v≤t by omega]

theorem ever (j : Int) (x : Row) (g : Bool) (v : List Job) :
    (∃t,alarm (row j x g v) j t) ↔ value g v=true :=
  ⟨fun ⟨t,a⟩ => ((all_time _ _ _ _ t).mp a).2.2,
   fun h => ⟨epoch v,(all_time _ _ _ _ _).mpr ⟨Nat.le_refl _,aligned v,h⟩⟩⟩

/-- The state at any later cycle remains an actual one-cell control. -/
theorem Live.write (h : Live x j t b) (d : Bool) :
    Live (put (run x t) (j-t+1) d) (j-t) 0 d := by
  constructor
  · have f := congrArg Prod.fst h.carry
    simp only [readAt,show j+1-↑t-1=j-↑t by omega] at f
    simp [readAt,run,put,f,show j-↑t≠j-↑t+1 by omega]
  intro n
  have e (i : Int) (l : i+n<j-t) :
      run (put (run x t) (j-t+1) d) n i=run (run x t) n i := by
    apply light_cone
    intro a _ r
    rw [put,if_neg (by omega)]
  rw [Nat.zero_add,←h.clock n,show j-↑t-1=j-1-↑t by omega,←later,
    readAt,readAt,e _ (by omega),e _ (by omega)]

end Rule30.LampStop.Borrow.Drum

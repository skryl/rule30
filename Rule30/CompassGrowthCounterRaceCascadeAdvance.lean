import Rule30.CompassGrowthCounterRaceCascadeLayout

/-!
Every stage is physically observable at the same four sites,
including all intermediate positive samples. The stationary
detector first reports the earliest hot member of the list.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Queue.Flare (lit)
open Stop (detector)
open Center.Reverse (word short)

variable {p s n i k : Nat} {ns : List Nat} {z : Row}

theorem Ready.dark (a : Ready p s (n::ns) z) (h : s+k≤finish p n) (q : s≤visit p n) :
    ¬lit (run z k) := by
  rw [(a.mount q).dark (by unfold gap;omega)]
  have f := a.ideal.through q h
  rw [lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
  exact darkBefore p n h

theorem Ready.hot (a : Ready p s (n::ns) z) (h : s≤visit p n)
    (e : send (phase n)=true) : Queue.Flare.first z (visit p n-s+20) := by
  have m := a.mount h
  have q := (a.ideal.contact h).hot e
  refine ⟨?_,?_⟩
  · rw [m.dark (by unfold gap finish;omega),run_add];exact q.1
  intro t l
  by_cases b : s+t≤visit p n
  · exact a.dark (by unfold finish;omega) h
  rw [m.dark (by unfold gap finish;omega),
    show t=visit p n-s+(t-(visit p n-s)) by omega,run_add]
  exact q.2 _ (by omega)

def look (p s i : Nat) (z : Row) := run z (visit p i-s)

theorem Ready.pins (a : Ready p s (n::ns) z) (l : s≤visit p i) (q : i≤n) :
    let w := look p s i z
    w 4=(decide (i=n) && send (phase i)) ∧ w 5=decide (i=n) ∧ w 6=false ∧ w 7=true := by
  have h : visit p i≤visit p n := by unfold visit;omega
  have m := a.mount (Nat.le_trans l h)
  have e := Nat.add_sub_of_le l
  have low_eq := a.ideal.low (k:=visit p i-s) (by omega)
  rw [e] at low_eq
  have f (j : Int) (u : 4≤j) (v : j<6) : look p s i z j=sample p n i j := by
    rw [look,m.above (by unfold gap finish;omega),low_eq j v,sample,
      together _ _ (by unfold visit meet;omega) h v]
  have stamp := a.ideal.stamps (k:=visit p i-s) (by omega)
  rw [e,←m.sameStamp (by unfold gap finish;omega),Stamp,
    show visit p i%11=6 by unfold visit base;omega] at stamp
  have g := (by decide +kernel : ∀ v : Fin 512,(limit 6).testBit v.val=true →
    v.val.testBit 0=false ∧ v.val.testBit 1=true) ⟨word (look p s i z) 6 9,short ..⟩ stamp
  dsimp only at g
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at g
  have b := contactPins p n q
  exact ⟨(f _ (by decide) (by decide)).trans b.1,(f _ (by decide) (by decide)).trans b.2.1,g⟩

theorem Ready.raw (a : Ready p s (n::ns) z) (l : s≤visit p i) (q : i≤n) :
    let w := look p s i z
    zero w=decide (i=n) ∧ (∀ v,zero (Growth.replace w 5 v)=v) ∧
      (i=n → stop w=send (phase i) ∧ ∀ v,stop (Growth.replace w 4 v)=v) := by
  obtain ⟨b,c,d,f⟩ := a.pins l q
  have first (x : Row) : zero x= !localRule (x 5) (x 6) (x 7) := rfl
  have last (x : Row) : stop x= !localRule (x 4) (x 5) (x 6) := rfl
  dsimp only
  refine ⟨by simp [first,c,d,f,localRule],by simp [first,Growth.replace,d,f,localRule],?_⟩
  rintro rfl
  simp [last,Growth.replace,b,c,localRule]

theorem Ready.verdict (a : Ready p s ns z) (g : Spaced p s ns) :
    detector.eventually z ↔ ∃ n∈ns,send (phase n)=true := by
  induction ns generalizing s z with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,iff_false]
    rintro ⟨t,f⟩
    exact (heldAfter a.empty (by omega) t).1.quiet (by decide) (by unfold color;omega)
      ((Stop.fires _).mp f)
  | cons n ns ih =>
    rw [Spaced] at g
    have h : s≤visit p n := by omega
    cases e : send (phase n)
    · have b := ih (a.tail h g.2 e) g.2
      constructor
      · rintro ⟨t,f⟩
        by_cases u : t≤gap p s n
        · exact False.elim (a.dark (by unfold gap at u;unfold finish at *;omega) h ((Stop.fires _).mp f))
        obtain ⟨i,l,m⟩ := b.mp ⟨t-gap p s n,by
          rw [←run_add,Nat.add_sub_of_le (by omega)];exact f⟩
        exact ⟨i,List.mem_cons_of_mem _ l,m⟩
      rintro ⟨i,l,m⟩
      rcases List.mem_cons.mp l with rfl|v
      · rw [e] at m;contradiction
      obtain ⟨t,f⟩ := b.mpr ⟨i,v,m⟩
      exact ⟨_,by rw [run_add];exact f⟩
    exact iff_of_true ⟨_,(Stop.fires _).mpr (a.hot h e).1⟩ ⟨n,List.mem_cons_self,e⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade

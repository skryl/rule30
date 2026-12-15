import Rule30.CompassBellCrestGlimpsePattern

/-!
Every ordinary tick is covered, with no restriction on the
continuation at or above a+8. The first 010 and the first pair
of highs both precede Flare's transported 0011 by 24+26n ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Queue.Flare (site flightTime rings first)
open Queue.Flare.Port (Ready Waiting Call request firstRequest)

def Starts (f : Row → Prop) (x : Row) (t : Nat) :=
  f (run x t) ∧ ∀ u<t, ¬f (run x u)

def First (x : Row) (a : Int) := Starts (sign a).fires x
def Together (x : Row) (a : Int) := Starts (pair a) x

variable {x : Row} {a : Int} {j t n : Nat}

theorem quiet (h : Ready x a) (e : ∀ i≤t/11,¬request x a i) :
    dark a (run x t) := by
  rcases Queue.Flare.Port.before (j:=t/11) h (fun i l => e _ (by omega)) with p|p
  · have r := absent p (t%11) (by omega)
    rwa [←run_add,show 11*(t/11)+t%11=t by omega] at r
  exact False.elim (e _ (by omega) p.pair)

theorem launch (h : Ready x a) (e : firstRequest x a j) :
    First x a (11*j+5) ∧ Together x a (11*j+5) := by
  have b : Call (run x (11*j)) a := by
    rcases Queue.Flare.Port.before h e.2 with p|p
    · have z := p.matching
      have r := e.1
      rw [r.1,r.2] at z
      contradiction
    exact p
  have earlier (u : Nat) (l : u<11*j+5) : dark a (run x u) := by
    by_cases k : u<11*j
    · exact quiet h (fun i v => e.2 i (by omega))
    have r := prior b (u-11*j) (by omega)
    rwa [←run_add,show 11*j+(u-11*j)=u by omega] at r
  have z := shown b
  rw [←run_add] at z
  exact ⟨⟨z.1,fun u l => (earlier u l).1⟩,z.2,fun u l => (earlier u l).2⟩

theorem unique {f : Row → Prop} (e : Starts f x j) (v : Starts f x t) : j=t := by
  rcases Nat.lt_trichotomy j t with l|l|l
  · exact False.elim (v.2 _ l e.1)
  · exact l
  exact False.elim (e.2 _ l v.1)

theorem priorRequest (h : Ready x a) (e : ¬dark a (run x t)) :
    ∃ j,firstRequest x a j := by
  have g : ∃ i≤t/11,request x a i := by
    apply Classical.byContradiction
    intro r
    exact e (quiet h (fun i l v => r ⟨i,l,v⟩))
  obtain ⟨i,_,u⟩ := g
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : ∃ k<i,request x a k
    · obtain ⟨k,l,v⟩ := b
      exact ih k l (by omega) v
    exact ⟨i,u,fun k l v => b ⟨k,l,v⟩⟩

theorem precise (h : Ready x a) :
    First x a t ↔ ∃ j,firstRequest x a j ∧ t=11*j+5 := by
  constructor
  · intro e
    obtain ⟨j,g⟩ := priorRequest (t:=t) h (fun d => d.1 e.1)
    exact ⟨_,g,unique e (launch h g).1⟩
  rintro ⟨j,g,rfl⟩
  exact (launch h g).1

theorem both (h : Ready x a) : Together x a t ↔ First x a t := by
  rw [precise h]
  constructor
  · intro e
    obtain ⟨j,g⟩ := priorRequest (t:=t) h (fun d => d.2 e.1)
    exact ⟨_,g,unique e (launch h g).2⟩
  rintro ⟨j,g,rfl⟩
  exact (launch h g).2

theorem direct (h : Ready x a) : First x a (t+5) ↔ Early.First x a t := by
  rw [precise h]
  constructor
  · rintro ⟨j,v,e⟩
    rw [show t=11*j by omega]
    exact Early.observed h v
  intro e
  have g := Early.precise h e
  exact ⟨_,g.1,by omega⟩

theorem timing (h : Ready x (site n)) (t : Nat) :
    First x (site n) t ↔ first x (t+24+26*n) := by
  rw [precise h,Queue.Flare.Port.time h]
  constructor
  · rintro ⟨j,v,e⟩
    exact ⟨j,v,by unfold flightTime;omega⟩
  rintro ⟨j,v,e⟩
  exact ⟨j,v,by unfold flightTime at e;omega⟩

theorem gate (h : Ready x (site n)) : (sign (site n)).eventually x ↔ rings x := by
  rw [Queue.Flare.Port.exact h]
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨j,v⟩ := priorRequest (t:=t) h (fun d => d.1 g)
    exact ⟨j,v.1⟩
  rintro ⟨j,q⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : ∃ i<j, request x (site n) i
    · obtain ⟨i,l,p⟩ := e
      exact ih i l p
    exact ⟨_,(launch h ⟨q,fun i l p => e ⟨i,l,p⟩⟩).1.1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse

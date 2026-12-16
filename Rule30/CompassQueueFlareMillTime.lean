import Rule30.CompassQueueFlareMillColumns

/-!
Every state of every admissible input uses the same five offsets.
No one must sample those offsets to detect the halt. All ticks
at the two final columns are covered, including startup.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
open Column.Heartbeat (lost breaks)
set_option Elab.async false

def offset (j : Nat) := [0,8,16,24,39][j]!
def stamp (j : Nat) := 572*(j/5)+offset (j%5)

variable {n i j k r t : Nat}

theorem increasing (l : i<j) : stamp i<stamp j := by
  have a : ∀ x y : Fin 5, x.val<y.val → offset x.val<offset y.val := by decide
  have e : ∀ x : Fin 5, offset x.val≤39 := by decide
  let x : Fin 5 := ⟨i%5,by omega⟩
  let y : Fin 5 := ⟨j%5,by omega⟩
  change 572*(i/5)+offset x.val<572*(j/5)+offset y.val
  by_cases u : i/5=j/5
  · have := a x y (by dsimp [x,y];omega)
    omega
  have := e x
  omega

theorem startAt (k : Nat) : stamp (5*k)=572*k := by
  rw [stamp,show 5*k/5=k by omega,show 5*k%5=0 by omega];rfl

theorem command (k : Nat) : stamp (head k)=event k := by
  rw [stamp,head,show (5*k+4)/5=k by omega,show (5*k+4)%5=4 by omega,event,Nat.add_comm];rfl

theorem candidate (k : Nat) : stamp (trial k)=pinAt k := by
  rw [stamp,trial,show (5*k+3)/5=k by omega,show (5*k+3)%5=3 by omega,pinAt,Nat.add_comm];rfl

theorem sync (n i : Nat) : stamp (finish n i)=event (last n i) := command _

theorem station (h : i≤n) : Station (board n i) (last n i) := by
  rw [atZero h];exact ready _ h

theorem activePin (n k : Nat) : run (board n (n+1)) (pinAt k) 10=true := by
  rw [neutral,background _ _ (by unfold bound gate;omega),
    same (j:=48+39*24) (by unfold pinAt;omega)]
  decide

theorem heads (h : i≤n+1) (l : i≤n → k≤last n i) :
    (state (input n i) (trial k)).tape.head?=some (run (board n i) (stamp (trial k)) 10) := by
  rw [candidate]
  rcases Nat.eq_or_lt_of_le h with rfl|u
  · rw [activePin];exact active _ _
  have a : i≤n := by omega
  rcases Nat.eq_or_lt_of_le (l a) with rfl|b
  · rw [singleton a,(station a).raw];rfl
  rw [(station a).earlier b];exact before a b

theorem missed (h : i≤n) : breaks (board n i) (stamp (finish n i)) := by
  rw [sync];exact (station h).missing

theorem never (n t : Nat) : ¬lost (board n (n+1)) t := by
  rw [neutral]
  intro e
  have u := (Column.Heartbeat.event (armedIdle n (p:=0) (by omega))).mp
    (show ∃ j,lost (localRow (idle n) 0) j by exact ⟨t,by rw [show localRow (idle n) 0=idle n by funext i;simp [localRow,slide]];exact e⟩)
  exact silentIdle n (by omega : 0≤last n n) u

theorem byStep (h : i≤n+1) (j : Nat) :
    CTS.halted (state (input n i) j) ↔ ∃ t≤stamp j,lost (board n i) t := by
  rw [halted h]
  constructor
  · rintro ⟨u,l⟩
    refine ⟨_,?_,(missed u).1⟩
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact Nat.le_refl _
    exact Nat.le_of_lt (increasing b)
  rintro ⟨t,l,e⟩
  rcases Nat.eq_or_lt_of_le h with rfl|u
  · exact False.elim (never _ _ e)
  have v : i≤n := by omega
  refine ⟨v,Nat.le_of_not_gt ?_⟩
  intro b
  exact Column.Heartbeat.incompatible e ((missed v).2 _ e.1 (Nat.lt_of_le_of_lt l (increasing b)))

theorem timed (h : i≤n+1) (t : Nat) :
    breaks (board n i) t ↔ ∃ j,Exhaust (input n i) j ∧ t=stamp j := by
  constructor
  · intro e
    rcases Nat.eq_or_lt_of_le h with rfl|u
    · exact False.elim (never _ _ e.1)
    have g : i≤n := by omega
    have a := ((Column.Heartbeat.first_miss (station g).armed).mp e).unique (station g).alarm
    exact ⟨_,exhaustion g,by rw [sync];omega⟩
  rintro ⟨j,p,rfl⟩
  obtain ⟨u,l⟩ := (halted h).mp p.1
  have e : j=finish n i := by
    by_cases v : finish n i<j
    · exact False.elim (p.2 _ v (exhaustion u).1)
    omega
  rw [e];exact missed u

theorem correct (h : i≤n+1) :
    let w := input n i
    let x := code.row w
    (Halts CTS.next CTS.halted (start w) ↔ ∃ t,lost x t) ∧
    (Halts CTS.next CTS.halted (start w) ↔ ∃ t,double (trace x 2) t) ∧
    (Halts CTS.next CTS.halted (start w) ↔ ∃ t,triple (trace x 10) t) ∧
    (∀ t,breaks x t ↔ ∃ j,Exhaust w j ∧ t=stamp j) := by
  refine ⟨?_,?_,?_,timed h⟩ <;> rw [language h]
  · exact ⟨fun u => ⟨_,(missed u).1⟩,by
      rintro ⟨t,p⟩
      by_cases b : i≤n
      · exact b
      rw [show i=n+1 by omega] at p
      exact False.elim (never n _ p)⟩
  · exact ⟨fun u => ⟨_,(station u).pair.1⟩,by
      rintro ⟨t,p⟩
      by_cases b : i≤n
      · exact b
      change double (trace (board n i) 2) t at p
      rw [show i=n+1 by omega,neutral] at p
      exact False.elim (noPair n t (p:=0) (by omega) p)⟩
  exact ⟨fun u => ⟨_,(station u).triple.1⟩,by
    rintro ⟨t,p⟩
    by_cases b : i≤n
    · exact b
    change triple (trace (board n i) 10) t at p
    rw [show i=n+1 by omega,neutral] at p
    exact False.elim (noPin n t (p:=0) (by omega) p)⟩

theorem threeDates (h : i≤n) :
    let x := board n i
    let a := last n 0
    let b := a-(n+2)
    First (double (trace x (clock a))) (stamp (head i)) ∧
    First (double (trace x (clock b))) (stamp (head (i+1+(n+1)))) ∧
    First (double (trace x 2)) (stamp (finish n i)) ∧
    First (triple (trace x 10)) (stamp (trial (last n i))) := by
  have s := station h
  dsimp only
  rw [command,command,sync,candidate]
  have v := (s.columns (p:=last n 0) (by unfold last;omega)).2
  have w := (s.columns (p:=last n 0-(n+2)) (by unfold last;omega)).2
  rw [show last n i-last n 0=i by unfold last;omega] at v
  rw [show last n i-(last n 0-(n+2))=i+1+(n+1) by unfold last;omega] at w
  exact ⟨v,w,s.pair,s.triple⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill

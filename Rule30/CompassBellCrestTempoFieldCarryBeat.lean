import Rule30.CompassBellCrestTempoFieldCarryList

/-! A compact Flare termination. Its phase is independent of the
number and contents of the cards. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Column.Heartbeat (pulse)

def dateAt (n : Nat) := 314+30580*n
variable {x z : Row} {n : Nat} {a b : Bool} {y : Nat → Bool} {u : List Card}

theorem base (h : End (run x (1668*n)) n a) : Base x (site 0) 47 := by
  exact Key.exterior h.1 (by unfold station Key.address gate;omega) (by unfold station;omega)

theorem armed (h : End (run x (1668*n)) n a) : Armed x (site 0) := by
  have g := base h
  obtain ⟨s,j,p,e⟩ := Key.displacement h.1
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 by rfl] at e
  have far : 13≤s := by unfold station Key.address gate at e;omega
  have v (i : Int) (hi : i<13) : x i=bit (47+(i-site 0)) := by
    rw [p.1 _ (by omega),same (i:=Key.phase j+(i-s)) (j:=Key.phase j+(i-143-s)) (by omega),
      ←p.1 (i-143) (by omega),g _ (by unfold site;omega)]
    exact same (by omega)
  refine ⟨g,?_⟩
  change Center.Reverse.word x 9 4 = 8
  rw [Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,
    Center.Reverse.word,v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  decide

theorem normal (h : End (run x (1668*n)) n a) :
    FieldBeat.clock (FieldBeat.column x) (dateAt n) a := by
  have g := armed h
  have t := Key.starting (base h)
  have q : run x (1668*n) (Key.tap (station n))=a := h.2
  cases a
  · have u : ¬rings x := by rw [Key.exact t h.1,q];decide
    refine ⟨by unfold dateAt;omega,fun i _ => ?_,by intro e;contradiction⟩
    exact (Column.Heartbeat.forever g u i).trans (Column.Heartbeat.pattern 0 i)
  have p : Flare.first x (dateAt n+1) := by
    rw [show dateAt n+1=1668*n+3+26*(station n+2) by unfold dateAt station;omega]
    exact Key.sent t h.1 q
  obtain ⟨l,r,w,v⟩ := Column.Heartbeat.clock g p
  refine ⟨l,?_,fun _ => ⟨(Column.Heartbeat.pattern 0 _).symm.trans w,v⟩⟩
  intro i d
  exact (r i (d.resolve_right (by decide))).trans (Column.Heartbeat.pattern 0 i)

theorem phase (n i : Nat) :
    Column.Heartbeat.high (station n-10) i=pulse (1668*n+i) := by
  rw [Column.Heartbeat.pattern,pulse,pulse,
    show (i+7*(station n-10))%11=(1668*n+i)%11 by unfold station;omega]

theorem full (h : End (run x (1668*n)) n a) (g : End z n b)
    (f : ∀i<1668*n,y i=run x i 2) (w : ∀i,y (1668*n+i)=run z i 2) :
    FieldBeat.clock y (dateAt n) b := by
  have r := Column.ready g.1 (by unfold station;omega)
  have lead : 1668*n≤dateAt n := by unfold dateAt;omega
  have q : z (Key.tap (station n))=b := g.2
  have ready (l : b=true) := Column.Heartbeat.clock (t:=dateAt n-1668*n) r (by
    rw [show dateAt n-1668*n+1=3+26*(station n+2) by unfold dateAt station;omega]
    exact Key.posted g.1 (q.trans l))
  refine ⟨by unfold dateAt;omega,?_,?_⟩
  · intro i u
    by_cases e : i<1668*n
    · exact (f i e).trans ((normal h).2.1 _ (Or.inl (by omega)))
    have v := w (i-1668*n)
    rw [Nat.add_sub_of_le (by omega : 1668*n≤i)] at v
    rw [v,←Nat.add_sub_of_le (by omega : 1668*n≤i),Nat.add_sub_cancel_left,←phase]
    cases b
    · exact Column.Heartbeat.forever r (by rw [Key.atRest g.1,q];decide) _
    exact (ready rfl).2.1 _ (by simp at u;omega)
  intro l
  obtain ⟨_,_,hi,lo⟩ := ready l
  have v := w (dateAt n-1668*n)
  rw [phase,Nat.add_sub_of_le lead] at hi
  rw [Nat.add_sub_of_le lead,lo] at v
  exact ⟨hi,v⟩

theorem Ready.clock (h : Ready x u.length u a) :
    FieldBeat.clock (FieldBeat.column x) (dateAt u.length) (eval u a) :=
  normal h.finish

theorem Ready.alarm (h : Ready x u.length u a) (i : Nat) :
    Column.Heartbeat.breaks x i ↔ eval u a=true ∧ i=dateAt u.length := h.clock.time i

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry

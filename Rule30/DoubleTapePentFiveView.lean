import Rule30.DoubleTapePentFiveEdge

/-! Three local laws suffice. At its label's slot the bit is low, it
rejoins known background soon afterwards, and the seam breaks that
background. This imposes no condition at all on loading. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {x y : Row} {q : State} {i j t : Nat} {p : Stream}
  {s : Nat → State} {f : Nat → Bool}

def read (a : Nat → Row) (t : Nat) := a t (-500)

structure View (f : Nat → Bool) (s : Nat → State) : Prop where
  low : ∀ i,f (6566*i+slot (s i))=false
  late : ∀ i t,slot (s i)+25≤t → t≤6068 → f (6566*i+t)=plain t
  edge : ∀ i,f (6566*i+6069)≠plain 6069

def Emissions (a : Nat → Row) (s : Nat → State) :=
  ∀ i, ∃ (p : Stream) (n : Nat) (x : Row), PeriodTest.Answer x (Stream.tape p n) (s i) ∧
    ∀ t,1118≤t → t<6566 → a (6566*i+t)=run x (t-663)

private theorem locate (x : Row) (l : 1118≤t) :
    run x (t-663) (-500)=
    frame (shift (run x 455) (-464)) (t-1118) (-36-↑(t-1118:Nat)) := by
  rw [move,shift,frame,←run_add,show 455+(t-1118)=t-663 by omega]
  apply congrArg (run x _)
  omega

theorem Emissions.view {a : Nat → Row} (h : Emissions a s) : View (read a) s := by
  constructor
  · intro i
    obtain ⟨p,j,x,c,e⟩ := h i
    have b := geometry (s i)
    rw [read,e _ (by omega) (by omega),locate x (by omega)]
    exact strike c.cross
  · intro i t l u
    obtain ⟨p,j,x,c,e⟩ := h i
    have b := geometry (s i)
    rw [read,e _ (by omega) (by omega),locate x (by omega)]
    exact calm c.cross l u
  intro i
  obtain ⟨p,j,x,c,e⟩ := h i
  rw [read,e _ (by decide) (by decide),locate x (by decide)]
  exact FiveRead.edge c.cross (Stream.supply _ _)

theorem stream (h : Flash.Regular 10 p) (q : State) :
    Emissions (run (Stream.input p q)) (PeriodTest.sample p q) := by
  intro i
  have e := (Stream.execute p q i).1
  rw [h.clock] at e
  refine ⟨p,i+1,_,PeriodTest.output (h i) e.prepared e.2,?_⟩
  intro t l u
  rw [←run_add,←run_add,Nat.add_sub_of_le (by omega)];rfl

theorem View.steady (h : View f s) (i : Nat) (l : 1626≤t) (u : t≤5967) :
    f (6566*i+t)=f (6566*i+t+101) := by
  have b := geometry (s i)
  rw [Nat.add_assoc,h.late _ _ (by omega) (by omega),h.late _ _ (by omega) (by omega),
    repeats (by omega)]

theorem View.broken (h : View f s) (i : Nat) :
    f (6566*i+5968)≠f (6566*i+6069) := by
  have b := geometry (s i)
  rw [h.late _ _ (by omega) (by decide),←repeats (t:=5968) (by decide)]
  exact Ne.symm (h.edge i)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.FiveRead

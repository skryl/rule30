import Rule30.DoubleTapePentRadixThreeAlarm
import Rule30.TwoColumn

/-! On every checked 792-command Holly return, a fixed block of
15,601 raw samples at the sensor identifies the full register map.
This uses no assumption on the incoming label, the eastern history
or the next program. -/
namespace Rule30.TagRelay.Scope
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open HiddenTile.Holly.Home.Radix.Station (Round circuit)
open Fir (view)

def spatial (x z : Row) :=
  ∀j : Int, -68568≤j → j< -52967 → run x 965 j=run z 965 j
def temporal (x z : Row) :=
  ∀k : Nat,52118≤k → k≤67718 → run x (965+k) sensor=run z (965+k) sensor

def probe (p : Control) (y : Row) (i : Value) := Holly.pack (circuit p y) i

variable {p q : Control} {x y z w : Row} {i j : Value} {k : Nat} {a : Int}

theorem tested (p : Control) (y : Row) (i : Value) : Round (probe p y i) i p y :=
  Holly.packed _ _

theorem low (g : Round x i p y) (h : Round z j p y) (b : a< -790) :
    run x 965 a=run z 965 a := by
  have e := (g.signal.2.1 (a+790) (by omega)).trans (h.signal.2.1 _ (by omega)).symm
  rwa [start,start,view,view,show (-790:Int)+(a+790)=a by omega] at e

theorem upper (g : Round x i p y) (h : Round z i q w)
    (b : -52967≤a) (u : a< -482) : run x 965 a=run z 965 a := by
  have e : start x (a+790)=start z (a+790) := by
    by_cases v : a+790<0
    · rw [g.signal.2.1 _ v,h.signal.2.1 _ v,arm,arm,
        if_neg (by unfold rail;omega),if_neg (by unfold rail;omega)]
    have d := (g.signal.2.2 (a+790).toNat (by omega)).trans
      (h.signal.2.2 (a+790).toNat (by omega)).symm
    rwa [show (0:Int)+↑(a+790).toNat=a+790 by omega] at d
  rwa [start,start,view,view,show (-790:Int)+(a+790)=a by omega] at e

theorem window (g : Round x i p y) (h : Round z i p w) (b : -68568≤a) (u : a< -482) :
    run x 965 a=run z 965 a := by
  by_cases t : -52967≤a
  · exact upper g h t u
  rw [low g (tested p y i) (by omega),low h (tested p w i) (by omega)]
  apply light_cone
  intro r l _
  rw [probe,probe,Holly.pack,Holly.pack]
  split
  · exact Radix.Station.same p (by assumption) (fun _ _ _ => False.elim (by omega))
  rfl

theorem same_space (g : Round x i p y) (h : Round z j p w) : spatial x z := by
  intro a b c
  rw [low h (tested p w i) (by omega)]
  exact window g (tested p w i) b (by omega)

theorem readyEast (p q : Control) (y w : Row) (i : Value) (l : -1447≤a) :
    probe p y i a=probe q w i a := by
  rw [probe,probe,Holly.pack,Holly.pack]
  split
  · rename_i b
    rw [circuit,circuit,Launch,Launch]
    apply batchSame send outgoing b
    intro r u _
    change a+19*↑(25:Nat)≤r at u
    rw [cold,cold]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro t v _
      rw [view,view,arm,arm,if_neg (by unfold rail;omega),if_neg (by unfold rail;omega)]
    rfl
  rfl

theorem completeEast (p q : Control) (y w : Row) (i : Value) (b : -52967≤a) :
    run (probe p y i) 965 a=run (probe q w i) 965 a := by
  by_cases u : a< -482
  · exact upper (tested p y i) (tested q w i) b u
  apply light_cone
  intro j l _
  exact readyEast _ _ _ _ _ (by omega)

theorem spatial.transfer (g : Round x i p y) (h : Round z j q w)
    (d : spatial x z) (r : Value) (l : -68568≤a) :
    run (probe p y r) 965 a=run (probe q w r) 965 a := by
  by_cases b : -52967≤a
  · exact completeEast _ _ _ _ _ b
  rw [low (tested p y r) g (by omega),low (tested q w r) h (by omega)]
  exact d _ l (by omega)

/-- Equality of the western strip also fixes every internal sample
in its forward cone for every possible incoming label. -/
theorem spatial.predict (g : Round x i p y) (h : Round z j q w)
    (d : spatial x z) (r : Value) (t : Nat) (a : Int)
    (l : 965≤t) (u : (t:Int)-a≤69533) :
    run (probe p y r) t a=run (probe q w r) t a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [run_add,run_add]
  apply light_cone
  intro v b _
  exact d.transfer g h _ (by omega)

theorem emitted (g : Round x i p y) (h : Round z j q w) (d : spatial x z) (r : Value) :
    p.next r=q.next r := by
  have e (a : Int) (u : 4≤a) :
      run (probe p y r) period a=run (probe q w r) period a := by
    exact d.predict g h r _ _ (by decide) (by unfold period;omega)
  have v := Packet.cells (tested p y r).returns
  have b := Packet.cells (tested q w r).returns
  have back (i : Value) : codeValue [i.val.testBit 2,i.val.testBit 1,i.val.testBit 0]=i :=
    by decide +revert +kernel
  have u := back (p.next r)
  rw [←v.1,←v.2.1,←v.2.2,e _ (by decide),e _ (by decide),e _ (by decide),
    b.1,b.2.1,b.2.2,back] at u
  exact u.symm

theorem table (g : Round x i p y) (h : Round z j q w) (d : spatial x z) :
    p.next=q.next := funext (emitted g h d)

theorem temporal.space (g : Round x i p y) (h : Round z j q w) (d : temporal x z) :
    spatial x z := by
  have b (u : Nat) (l : u<67719) :
      run (view (run (probe p y 4) 965) sensor) u 0=
        run (view (run (probe q w 4) 965) sensor) u 0 := by
    rw [Fir.view_run,Fir.view_run,←run_add,←run_add,view,view,Int.add_zero]
    by_cases c : u<52118
    · rw [run_add,run_add];apply light_cone
      intro r t _
      exact completeEast _ _ _ _ _ (by unfold sensor at t;omega)
    rw [(tested p y 4).equal g (by omega) (by omega),
      (tested q w 4).equal h (by omega) (by omega)]
    exact d _ (by omega) (by omega)
  intro a l u
  have m := Two.Column.west (fun r v => show view (run (probe p y 4) 965) sensor r=
      view (run (probe q w 4) 965) sensor r from
      completeEast _ _ _ _ _ (by unfold sensor;omega)) b (a-sensor) (by unfold sensor;omega)
  rw [view,view,show sensor+(a-sensor)=a by omega] at m
  rw [low g (tested p y 4) (by omega),low h (tested q w 4) (by omega)]
  exact m

theorem spatial.time (g : Round x i p y) (h : Round z j q w) (d : spatial x z) :
    temporal x z := by
  intro k b l
  rw [g.equal (tested p y 4) (by omega) (by omega),
    h.equal (tested q w 4) (by omega) (by omega),run_add,run_add]
  apply light_cone
  intro a r _
  exact d.transfer g h _ (by unfold sensor at r;omega)

theorem identifies (g : Round x i p y) (h : Round z j q w) (d : temporal x z) :
    p.next=q.next := table g h (d.space g h)

theorem same_time (g : Round x i p y) (h : Round z j p w) : temporal x z :=
  (same_space g h).time g h

end Rule30.TagRelay.Scope

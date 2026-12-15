import Rule30.CompassBellCrestTempoFieldCarryBeat

/-! Every edit experiment starts at the same original row. The
second date is that of the ordinary second launch. Its raw bit
has not changed under the earlier intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry

def trace (x : Row) (p : Nat) (j : Int) (a e f : Bool) (i : Nat) :=
  if i<p then run x i 2
  else if i<p+delay a then run (first (run x p) (j-1182) e) (i-p) 2
  else run (next (run x p) (j-1182) a e f) (i-(p+delay a)) 2

def history (x : Row) (u : List Card) (c : Card) (v : List Card) (a e f : Bool) :=
  trace x (time u+1100) (slot (u++c::v).length (c::v)) (eval u a) e f

variable {x : Row} {u v : List Card} {c : Card} {a e f : Bool}

theorem early (p : Nat) (j : Int) (a e f : Bool) (i : Nat) (h : 1070+↑i<j) :
    trace x p j a e f i=run x i 2 := by
  rw [trace]
  split
  · rfl
  split
  · rw [first,Duo.remote _ _ _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]
  rw [next,Duo.remote _ _ _ _ (by omega),←run_add,first,
      Duo.remote _ _ _ _ (by omega),←run_add]
  congr 2
  omega

theorem later (x : Row) (u : List Card) (c : Card) (v : List Card) (a e f : Bool) (i : Nat) :
    let j := slot (u++c::v).length (c::v)
    history x u c v a e f (1668*(u++c::v).length+i)=
      run (run (trial (run x (time u)) j (eval u a) e f) (time v)) i 2 := by
  have p := date (eval u a)
  dsimp only [history,trace]
  rw [if_neg (by unfold time;rw [List.length_append,List.length_cons];omega),
      if_neg (by unfold time;rw [List.length_append,List.length_cons];omega),
      trial,←run_add,←run_add,run_add x (time u) 1100]
  congr 2
  unfold time
  rw [List.length_append,List.length_cons]
  omega

theorem Ready.diagnostic (h : Ready x (u++c::v).length (u++c::v) a) (e f : Bool) :
    FieldBeat.clock (history x u c v a e f) (dateAt (u++c::v).length)
      (eval v (c.changed (eval u a) e f)) := by
  apply full h.finish (h.replay e f).2 _ (later x u c v a e f)
  intro i hi
  apply early
  rw [slot,tapPosition,List.length_append,List.length_cons] at *
  omega

theorem Ready.breaks (h : Ready x (u++c::v).length (u++c::v) a) (e f : Bool) (i : Nat) :
    FieldBeat.breaks (history x u c v a e f) i ↔
      eval v (c.changed (eval u a) e f)=true ∧ i=dateAt (u++c::v).length :=
  (h.diagnostic e f).time i

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry

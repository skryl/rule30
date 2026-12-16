import Rule30.DoubleRelayBobbinTrackLatchDuoEastWire

/-! At a single fixed origin per retry, observe a horizontal
0110 or 0000. During the subsequent flight this same test moves
west at speed one. At the destination, both payloads give a
vertical 0110 with different first-arrival times. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def bar (x : Row) (t : Nat) (a : Int) : Word :=
  [run x t (a-1),run x t a,run x t (a+1),run x t (a+2)]

def column (x : Row) (t : Nat) (a : Int) : Word :=
  [run x (t-1) a,run x t a,run x (t+1) a,run x (t+2) a]

theorem edge {x : Row} (g : TrackOrigin.Root x) (t : Nat) :
    run x (t+2) (0-↑t)=false := by
  have b := (g.1.after (t+1)).1
  rw [run,Rule30.step,show (0:Int)-↑t-1=0-↑(t+1:Nat) by omega,b,TrackOrigin.second g]
  rfl

theorem corners {x : Row} (g : TrackOrigin.Root x) {t : Nat} (l : 2≤t) :
    bar x t (0-↑t)=[false,true,true,false] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' l
  have a := g.1.after (k+2)
  rw [bar,a.2 _ (by omega),a.1,show (0:Int)-↑(k+2:Nat)+1=0-↑(k+1:Nat) by omega,
    TrackOrigin.second g (k+1),show (0:Int)-↑(k+2:Nat)+2=0-↑k by omega,edge g]

variable {P v : Word} {H : Prop} {i d j : Nat}

theorem recorded (h : Emitter P v H) (i d n : Nat) (l : 1≤eta P v i d) :
    column (row P v) (launch P v i d n+eta P v i d) (post P v i d n)=
      [false,true,true,false] := by
  obtain ⟨m,u⟩ := first h i d n
  rw [column,show launch P v i d n+eta P v i d-1 =
    launch P v i d n+(eta P v i d-1) by omega,m _ (by omega),u,Nat.add_assoc,Nat.add_assoc,
    remote h i d n (by omega),remote h i d n (by omega),
    ←Nat.add_assoc,←Nat.add_assoc,TrackOrigin.second (root P v),edge (root P v)]

theorem shifted (h : Emitter P v H) (i n : Nat) (l : j≤d) {y : Int}
    (a : -1≤y) (r : y≤2) :
    run (row P v) (launch P v i d n+j) (anchor P v i d n-↑j+y) =
      run (row P v) (early P v i+j) (0-↑(early P v i+eta P v i j:Nat)+y) := by
  have m := border P v i d n
  rw [post] at m
  have u := distance P v i d
  rw [launch,scene h (l:=by omega)]
  have z := meet P v i j
  congr 1
  rw [anchor,launch];omega

theorem spread (h : Emitter P v H) (i n : Nat) (l : j≤d) :
    bar (row P v) (launch P v i d n+j) (anchor P v i d n-↑j) =
      [false,samples P v true i,samples P v true i,false] := by
  have q (y : Int) := shifted h i n l (y:=y)
  have e : bar (row P v) (launch P v i d n+j) (anchor P v i d n-↑j) =
      bar (row P v) (early P v i+j) (0-↑(early P v i+eta P v i j:Nat)) := by
    have m := q (y:=0) (by decide) (by decide)
    simp only [Int.add_zero] at m
    rw [bar,bar,Int.sub_eq_add_neg (b:=1),Int.sub_eq_add_neg (b:=1),
      q (y:=-1) (by decide) (by decide),m,
      q (y:=1) (by decide) (by decide),q (y:=2) (by decide) (by decide)]
  rw [e]
  have z := radius P v i
  have y := phase P v i
  have u := (root P v).1.after (early P v i+j)
  cases b : samples P v true i
  · rw [eta,b,if_neg (by decide),bar,u.2 _ (by omega),u.2 _ (by omega),
      u.2 _ (by omega),u.2 _ (by omega)]
  rw [b,if_pos rfl] at y
  rw [eta,b,if_pos rfl,Nat.add_zero]
  exact corners (root P v) (by omega)

theorem fan (h : Emitter P v H) (i d n : Nat) :
    ∀ j, j≤d → run (row P v) (launch P v i d n+j) (anchor P v i d n-↑j)=
      samples P v true i := by
  intro j l
  have z := spread h i n l
  rw [bar] at z
  exact (List.cons.inj (List.cons.inj z).2).1

theorem anchor_word (h : Emitter P v H) (i d n : Nat) :
    bar (row P v) (launch P v i d n) (anchor P v i d n)=
      [false,samples P v true i,samples P v true i,false] := by
  simpa using spread h i n (Nat.zero_le d)

theorem arriving (h : Emitter P v H) (i d n : Nat) :
    (∀j, j<d → run (row P v) (launch P v i d n+j) (post P v i d n)=false) ∧
    run (row P v) (launch P v i d n+d) (post P v i d n)=samples P v true i :=
  ⟨fun _ l => (first h i d n).1 _ (Nat.lt_of_lt_of_le l (distance P v i d).1),
    fan h i d n _ (Nat.le_refl _)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank

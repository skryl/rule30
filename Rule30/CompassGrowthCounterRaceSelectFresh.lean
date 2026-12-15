import Rule30.CompassGrowthCounterRaceSelectCode

/-!
Change just the live selector at any reached Y probe. All later
blocks still have to run. Their output is tested against the
independent X front.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (terminal Socket lit)
open Stop (detector)

def edit (y i : Nat) (v : Bool) (z : Row) :=
  Growth.replace (run z (clock i)) (wire y i) v

theorem remaining (n : Nat) (v : Bool) : eval (segments n) v=spin v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g (ps qs : List Pins) (a : Bool) : eval (ps++qs) a=eval qs (eval ps a) := by
      induction ps generalizing a with
      | nil => rfl
      | cons p ps ih => rw [List.cons_append,eval,eval,ih]
    rw [segments,g,ih,spin]
    cases spin v n <;> rfl

variable {x y i t : Nat} {b v : Bool}

theorem openRail (g : i≤y) :
    Ready (edit y i v (rail y b)) (number y) (segments (y-i)) ∧
      value (edit y i v (rail y b)) (number y) (segments (y-i))=v := by
  have a : point (number y) (segments (y-i))=wire y i := by
    rw [wire,firstSite,base,point,point,size,ticks]
    unfold clock
    omega
  rw [edit,←a]
  exact ⟨(wired g b).1.replace v,by simp [value,Growth.replace]⟩

theorem laterTop (g : i≤y) (h : x<y ∨ spin v (y-i)=true)
    (l : clock i+t≤change (scale x)) {j : Int} (u : j≤17) :
    run (edit y i v (rail y b)) t j=run ether (clock i+t) j := by
  let k := (segments (y-i)).length
  have e : clock i+k=clock y := by unfold k;rw [size];unfold clock;omega
  obtain ⟨r,m⟩ := openRail (v:=v) (b:=b) g
  by_cases f : t≤k
  · have q := r.wall f
    change Queue.Flare.Base _ (Stop.left (number y)-32*(↑k-↑t)) _ at q
    rw [q _ (by unfold Stop.left Queue.Flare.gate number;unfold clock at e;unfold clock;omega),
      periodic]
    apply Queue.Flare.same
    unfold Stop.left Queue.Flare.gate number k clock
    rw [size]
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge f)
  obtain ⟨a,c⟩ := r.flow
  rw [m,remaining] at c
  rw [run_add,←Nat.add_assoc,e]
  cases q : spin v (y-i)
  · have p : x<y := h.resolve_right (by rw [q];decide)
    have f : clock y+d+100<due (scale y) := by
      unfold clock due scale
      unfold clock at e
      unfold clock change scale at l
      omega
    exact approaching a.socket (c.trans q) d f u
  exact protectedTop a.socket (c.trans q) d u

theorem laterHigh {j : Int} (l : right (scale x)+↑(clock i)+↑t<j) :
    run (edit y i v (board x y b)) t j=run (edit y i v (rail y b)) t j := by
  apply light_cone
  intro k m _
  simp only [edit,Growth.replace,ahead x y b (clock i) (j:=k) (by omega)]

theorem earlier (l : clock i+t+14≤change (scale x)) :
    detector.fires (run (edit y i v (board x y b)) t) ↔
      detector.fires (run (edit y i v (rail y b)) t) := by
  rw [Stop.fires,Stop.fires,lit,lit,laterHigh (by unfold right;omega),
    laterHigh (by unfold right;omega),laterHigh (by unfold right;omega),
    laterHigh (by unfold right;omega)]

theorem laterLow (g : i≤y) (h : x<y ∨ spin v (y-i)=true)
    (l : clock i+t≤change (scale x)) {j : Int} (u : j≤17) :
    run (edit y i v (board x y b)) t j=run (Race.lower (scale x)) (clock i+t) j := by
  induction t generalizing j with
  | zero =>
    rw [run,edit,Growth.replace,if_neg (by rw [wire,pointAt];unfold clock;omega),Nat.add_zero]
    by_cases r : y≤x
    · exact initialLow r (by unfold clock;omega) u
    exact below (.inl (by omega)) l u
  | succ t ih =>
    by_cases q : right (scale x)+↑(clock i)+↑(t+1:Nat)<j
    · rw [laterHigh q,laterTop g h l u,(under _).2 _ l _ (by omega)]
    have r : j≤11 := by unfold right at q;omega
    rw [run,Nat.add_succ,run,step,step,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select

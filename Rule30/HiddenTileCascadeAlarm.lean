import Rule30.HiddenTileClock
import Rule30.HiddenTileGenerated

/-!
A generated first marked command on an infinite family of inputs.
Both the stationary word and its location are fixed. Carrier length
and the common timing patch depend only on input length. The data
are copied from three initial symbols. The known candidate time
limits this construction to the stated family.
-/
namespace Rule30.HiddenTile.Watch

def base (n : Nat) := Station.edge (n+1)
def patch (n : Nat) (a b c : Bool) :=
  List.ofFn fun i : Fin (Phase.start n+56-base n).toNat => board n a b c (base n+↑i.val)

def code : Encoding where
  left := Station.code.left
  right := Phase.code.right
  start := fun w => base (w.length/8)
  data := fun w => patch (w.length/8) (w.reverse[2]?.getD false)
      (w.reverse[1]?.getD false) (w.reverse[0]?.getD false)

theorem counts (n : Nat) (a b c : Bool) :
    (Script.word n a b c).length/8=n ∧
    (Script.word n a b c).reverse=c::b::a::(Script.copies Script.pre n).reverse := by
  constructor
  · rw [Script.word,List.length_append,Script.length]
    change (8*n+3)/8=n
    omega
  rw [Script.word,List.reverse_append];rfl

theorem left (n : Nat) (a b c : Bool) (i : Int) (hi : i<base n) :
    board n a b c i=decide (i%2=1) := by
  rw [←Station.lower (n+1) false i hi,Station.seed,board]
  have v : i<edge n := by unfold edge base Station.edge Station.port at *;omega
  rw [if_pos v,if_pos (show i<Station.port (n+1) from v)];rfl

theorem right (n : Nat) (a b c : Bool) (i : Int) (hi : Phase.start n+56≤i) :
    board n a b c i=(tile false).testBit ((i-30-Phase.start n)%26).toNat := by
  have g := (layout n).2.2
  have h : Phase.port n≤Phase.start n := by unfold Phase.port Phase.lip;omega
  rw [board,if_neg (by omega),Cascade.shared _ _ _ _ _ (by omega),Phase.top _ _ _ _ (by omega)]

theorem encoded (n : Nat) (a b c : Bool) :
    code.row (Script.word n a b c)=board n a b c := by
  funext i
  obtain ⟨u,v⟩ := counts n a b c
  rw [Encoding.row]
  simp only [code,u,v,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  split
  · rename_i hi
    rw [left _ _ _ _ _ hi]
    have e : ∀ j, Station.code.left.read j=decide (j%2=0) := by
      intro j
      simp only [Station.code,Period.read,List.get_eq_getElem]
      by_cases g : j%2=0
      · simp [g]
      simp [show j%2=1 by omega]
    rw [e]
    unfold base Station.edge at *
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,u,v,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    rw [show base n+↑(i-base n).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have g : base n≤Phase.start n := by unfold base Station.edge Phase.start;omega
  rw [right _ _ _ _ _ (by omega)]
  simp only [Phase.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

theorem inputs (n : Nat) (a b c : Bool) (i : Int) :
    (board n false b c i≠board n true b c i ↔
      i=Phase.start n+28 ∨ i=Phase.start n+29) ∧
    (board n a false c i≠board n a true c i ↔
      i=Phase.port n+28 ∨ i=Phase.port n+29) ∧
    (board n a b false i≠board n a b true i ↔
      i=Phase.port n+2 ∨ i=Phase.port n+3) := by
  by_cases e : i<edge n
  · have g := layout n
    have h : Phase.port n≤Phase.start n := by unfold Phase.port Phase.lip;omega
    simp only [board,if_pos e,ne_eq,not_true_eq_false,false_iff];omega
  simp only [board,if_neg e]
  obtain ⟨r,s,t⟩ := Cascade.inputs n a b c (i-30)
  rw [r,s,t];omega

/-- The sum records the source parity after the first two data
commands. The next symbol records the head that controls the phase-3
append. At contact the last cell reads the marked predicate. -/
theorem couple (n : Nat) (a b c : Bool) :
    let x := code.row (Script.word n a b c)
    let s := Script.state n a b c
    run x (Phase.transit n+11) 31=decide ((s (8*n+2)).tape.length%2=0) ∧
    run x (Phase.transit n+23) 28=(s (16*n+3)).tape.head?.getD false ∧
    (run x (time n) 26=true ↔ Script.target.marked (s (16*n+6))) := by
  rw [encoded]
  have h := sequence n a b c
  dsimp only
  rw [h.2.1,h.2.2.1,h.2.2.2,Script.parity,(Script.read n a b c).2.1,
    Script.state,Script.exact]
  simp [and_assoc]

theorem verdict (n : Nat) (a b c : Bool) (t : Nat) :
    detector.fires (run (code.row (Script.word n a b c)) t) ↔
      t=time n ∧ Script.target.marked (Script.state n a b c (16*n+6)) := by
  rw [encoded,exact,Script.state,Script.exact]
  simp

theorem correct (n : Nat) (a b c : Bool) :
    Halts CTS.next Script.target.marked (CTS.initial Script.program (Script.word n a b c)) ↔
      detector.eventually (code.row (Script.word n a b c)) := by
  constructor
  · rintro ⟨k,h⟩
    have e := (Script.exact n a b c k).mp h
    exact ⟨time n,(verdict _ _ _ _ _).mpr ⟨rfl,(Script.exact _ _ _ _ _).mpr ⟨rfl,e.2⟩⟩⟩
  rintro ⟨t,h⟩
  exact ⟨16*n+6,((verdict _ _ _ _ _).mp h).2⟩

theorem arbitrary (bound : Nat) :
    ∃ n, (∀ k≤bound, ¬Script.target.marked (Script.state n false true false k)) ∧
      (∀ t≤bound, ¬detector.fires (run (code.row (Script.word n false true false)) t)) ∧
      detector.eventually (code.row (Script.word n false true false)) ∧
      ¬detector.eventually (code.row (Script.word n false true true)) := by
  let n := bound+1
  refine ⟨n,?_,?_,⟨time n,?_⟩,?_⟩
  · intro k hk h
    have := ((Script.exact n _ _ _ k).mp h).1
    unfold n at *;omega
  · intro t ht h
    have e := ((verdict _ _ _ _ _).mp h).1
    have g := (layout n).1
    unfold Phase.transit n at *;omega
  · rw [encoded,exact]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rintro ⟨t,h⟩
  rw [encoded,exact] at h
  exact Bool.false_ne_true h.2.2.2.symm

end Rule30.HiddenTile.Watch

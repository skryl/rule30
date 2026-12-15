import Rule30.WatchHeadCanalDualFast

/-! At the two possible observation times, the local raw mark
test is true exactly once on either positive and never on either
negative. This test does not consult the payload via a supplied
head index. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (shape Clock)
open Flare.Focus.Path (state elapsed)
set_option maxRecDepth 4500

variable (n : Nat) (a b : Bool)

theorem reports (i : Nat) : (clock n a b).RawReport (shape program) 3 i 0 ↔
    target.marked (state program (raw n a b) i) :=
  ((clock n a b).rawMarkedStep (p:=target) (rawClock n a b)
    ((clock n a b).start (p:=program) (w:=raw n a b) rfl) i).symm

theorem positiveRank : (clock n a true).E+age n a=launch (address n) (true::copies (n+1)) :=
  landing n a

theorem hit (j : Nat) (w : Tape) :
    let q := clock n a true
    q.parse (q.row (age n a)) j w=true ↔ j=address n ∧ w=true::copies (n+1) :=
  (clock n a true).parsed (positiveRank n a) j w

theorem first :
    let q := clock n a true
    let i := index n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 i (age n a) ∧ q.Mark program.size 3 (q.row (age n a)) := by
  have r := (reports n a true _).mpr (marked n a)
  refine ⟨r,fun j h e => (path n a true j h).2 ((reports n a true j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (rawClock n a true) r
  have f := g.edge (w:=raw n a true) rfl
  change entry n a true+u=launch (address n) (state program (raw n a true) (index n)).tape at f
  rw [reached] at f
  have h : u=age n a := Nat.add_left_cancel (f.trans (landing n a).symm)
  rw [←h]
  exact ⟨g,z⟩

theorem erased :
    let q := clock n a true
    ¬q.Mark program.size 3 (Fork.viewed q (address n+1) (date n a) 0) :=
  Fork.noMark (c:=clock n a true) (n:=age n a) (j:=address n)
    (v:=copies (n+1)) (positiveRank n a)
    (Fork.contrast (t:=date n a) (d:=0) (m:=age n a) rfl) _ _

private theorem aperture {c : Clock} {k : Nat} (h : c.Mark program.size 3 (c.row k)) :
    (c.E+k)%512=0 := by
  obtain ⟨j,w,l,q⟩ := h
  change j/3%4=3 at l
  have d : 2^9 ∣ launch j (true::w) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 9≤j)) (aligned ..)
  have f : 2^9 ∣ 2^(Fast.precision j (true::w)) :=
    Nat.pow_dvd_pow 2 (by unfold Fast.precision;omega)
  have r := congrArg (fun z : Nat => z%2^9) ((c.test _ _ _).mp q)
  dsimp only at r
  rw [Nat.mod_mod_of_dvd _ f,Nat.mod_mod_of_dvd _ f,Nat.mod_eq_zero_of_dvd d] at r
  exact r

theorem qualified (s : Bool) :
    let c := clock n a b
    c.Mark program.size 3 (c.row (age n s)) ↔ a=s ∧ b=true := by
  constructor
  · intro e
    have q := aperture e
    have d := landing n s
    have v : rank n%512=0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2
        (by unfold address index;omega : 9≤address n)) (aligned ..))
    change (entry n a b+age n s)%512=0 at q
    rw [offset] at d q
    cases a <;> cases b <;> cases s <;> simp only [Bool.toNat_true,Bool.toNat_false] at d q <;> first | exact ⟨rfl,rfl⟩ | omega
  rintro ⟨rfl,rfl⟩
  exact (first n a).2.2.2

theorem steady (i : Nat) (h : b=true → i≤index n) :
    ¬CTS.halted (state program (raw n a b) i) := by
  cases b
  · exact (sustained n a i).1
  rcases Nat.lt_or_eq_of_le (h rfl) with k|rfl
  · exact (path n a true i k).1
  rw [reached]
  intro e;cases e

theorem advancing (i : Nat) (h : b=true → i≤index n) :
    let q := clock n a b
    let x := state program (raw n a b) i
    let u := elapsed program (raw n a b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (raw n a b) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Flare.Focus.Path.move (rawClock n a b) (w:=raw n a b) rfl
  intro j l
  exact steady n a b j (fun e => by have := h e;omega)

end Rule30.Cable.Dual

import Rule30.Crossing.Cycle

/-!
A fixed periodic left background supplies the same controller at
every round. Every statement about a restored interface includes
the entire unread left program. Suffixes beyond the data word are
arbitrary, both before and after a write.
-/
namespace Rule30.PhaseReader.Memory.Route.Cycle
open MovingCounter Packet Plan.Packed Routing Strip
open Connect (local_eq turn_eq)

private theorem longer (o : Op) (y : Row) {m n : Nat} (le : n ≤ m) :
    Op.Pins (o.fill y m) (o.width+n) (o.fill y n) := by
  intro i lo hi
  induction m with
  | zero =>
    have z : n=0 := by omega
    subst n;rfl
  | succ m prev =>
    by_cases eq : m+1=n
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact prev (by omega)

private theorem congruent (o : Op) {y z : Row} {n : Nat} (h : Op.Pins y n z) :
    o.fill y n = o.fill z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i lo hi => h _ (by omega) hi)
    funext i
    rw [Op.fill,Op.fill]
    simp only [e,h _ (show -(↑(n+1):Int) ≤ -(n:Int)-1 by omega) (by omega)]

def paper : Nat → Row
  | 0 => fun _ => false
  | n+1 => block.fill (paper n) (52*n)

private theorem nested {m n : Nat} (le : n ≤ m) : Op.Pins (paper m) (52*n) (paper n) := by
  induction n generalizing m with
  | zero => intro i lo hi;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [paper,paper,show 52*(n+1)=block.width+52*n by change _=52+_;omega,
        ← congruent block (ih (m:=m) (by omega))]
      exact longer _ _ (by omega)

/-- Each cell of the infinite left program requires finite work. -/
def field : Row := fun i => paper (-i).toNat i

private theorem page (n : Nat) : Op.Pins field (52*n) (paper n) := by
  intro i lo hi
  by_cases h : n ≤ (-i).toNat
  · exact nested h _ lo hi
  exact (nested (n:=(-i).toNat) (m:=n) (by omega) i (by omega) hi).symm

theorem given (x : Row) (h : Same x field 0) :
    block.Present x ∧ Same (block.turn x) field 0 := by
  have use (n : Nat) : Op.Pins x (block.width+52*n) (block.fill (paper n) (52*n)) := by
    intro i lo hi
    rw [h i hi]
    exact page (n+1) _ (by change -(↑(52+52*n : Nat) : Int) ≤ i at lo;omega) hi
  refine ⟨(advance safeBlock (use 0)).1,?_⟩
  intro i hi
  exact ((advance safeBlock (use (-i).toNat)).2 i (by omega) hi).trans
    (page (-i).toNat _ (by omega) hi).symm

def Ready (x : Row) (q : Phase) := Same x field 0 ∧ Mark x q
def Recorded (x : Row) (u v : Bool) := Same x (write field) 0 ∧ Has x 0 13 (pair u v)
def Returned (x : Row) (u v : Bool) :=
  Same x (write field) 0 ∧ Has x 0 6 (6+16*v.toNat+32*u.toNat)

variable {x : Row} {q : Phase} {u v : Bool}

theorem Ready.next (h : Ready x q) : Ready (block.turn x) q.next :=
  let p := given x h.1
  ⟨p.2,turned p.1 h.2⟩

theorem Ready.write (h : Ready x q) :
    Same (write x) (write field) 0 ∧ Has (write x) 0 q.width q.input :=
  let p := command (given x h.1).1
  ⟨safeHead p h.1,written p h.2⟩

theorem record (h : Ready x .c) : Recorded (write x) true false := h.write
theorem lower (h : Ready x .a) : Returned (write x) true false := h.write
theorem upper (h : Ready x .b) : Returned (write x) false true := h.write

theorem supply (h : Same x (write field) 0) :
    bridge.Present x ∧ Same (launch x) field 0 := by
  obtain ⟨a,b⟩ := given field (fun _ _ => rfl)
  have p := program a
  have q : bridge.Present x := by
    intro i hi
    rw [h _ (by change -(46:Int)+↑i<0;change i<46 at hi;omega)]
    exact p i hi
  refine ⟨q,fun i hi => (safeBridge q h i hi).trans ?_⟩
  rw [← segment] at b
  exact b i hi

theorem Returned.next (h : Returned x u v) :
    Ready (launch x) (if v then .c else .b) :=
  let p := supply h.1
  ⟨p.2,early p.1 u h.2⟩

theorem Returned.rewrite (h : Returned x u v) (z : Bool) :
    Returned (change x false z) u z :=
  ⟨fun i hi => (change_same x false z i hi).symm.trans (h.1 i hi),
    change_early h.2 z⟩

theorem Recorded.next (h : Recorded x u v) :
    Ready (launch x) (action u v) :=
  let p := supply h.1
  ⟨p.2,gate p.1 h.2⟩

/-- Arbitrary replacement of both writes. Everything else is kept. -/
theorem Recorded.rewrite (h : Recorded x u v) (s t : Bool) :
    Recorded (change x s t) s t :=
  ⟨fun i hi => (change_same x s t i hi).symm.trans (h.1 i hi),
    change_input h.2 s t⟩

theorem Recorded.cells (h : Recorded x u v) :
    x 0 = u ∧ x 4 = v ∧ front x 5 0 = (u ^^ v) ∧ front x 5 4 = v :=
  let p := pair_data h.2
  ⟨p.1,p.2,packed_data (second (supply h.1).1 h.2).2⟩

theorem Recorded.command (h : Recorded x u false) :
    Has (front x 1) 0 11 (join 1 6 (28+(!u).toNat) 22) :=
  reread h.2

/-- Independent changes to either or both outputs work here too.
The updated low bit is read by the high-bit gate in the next marker. -/
theorem Recorded.again (h : Recorded x u v) (b e : Bool) :
    Ready (after (change (front x 5) b e)) (result u v b) := by
  obtain ⟨p,q⟩ := supply h.1
  obtain ⟨cmd,dat⟩ := second p h.2
  have eq := change_same (front x 5) b e
  have p' : (residual u v).Present (change (front x 5) b e) := by
    intro i hi
    rw [← eq _ (by change -(46:Int)+↑i<0;change i<46 at hi;omega)]
    exact cmd i hi
  refine ⟨?_,last p' (change_output dat b e)⟩
  intro i hi
  have e₁ := safeResidual u v cmd eq i hi
  rw [turn_eq,turn_eq] at e₁
  rw [← parts] at q
  exact e₁.symm.trans (q i hi)

/-- The two inputs are individual cells. -/
def seed (u v : Bool) : Row := fun i =>
  if i < 0 then write field i
  else if i < 13 then (pair u v).testBit i.toNat
  else false

theorem initialized (u v : Bool) : Recorded (seed u v) u v := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),show (0+(i:Int)).toNat=i by omega]

theorem right (u v : Bool) (i : Int) (hi : 12 < i) : seed u v i = false := by
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem direct (u v : Bool) :
    seed u v 0 = u ∧ seed u v 4 = v ∧
    ∀ i : Int, i ≠ 0 → i ≠ 4 → seed u v i = seed false false i := by
  have p := pair_data (initialized u v).2
  refine ⟨p.1,p.2,?_⟩
  intro i h₁ h₂
  by_cases neg : i < 0
  · rw [seed,seed,if_pos neg,if_pos neg]
  by_cases gt : 12 < i
  · rw [right _ _ _ gt,right _ _ _ gt]
  have h := (initialized false false).rewrite u v
  have eq := ((initialized u v).2 i.toNat (by omega)).symm.trans (h.2 _ (by omega))
  rwa [show 0+↑i.toNat = i by omega,change,if_neg h₁,if_neg h₂] at eq

theorem cycle (u v : Bool) : Tail.Return (seed u v) 0 36 52 := by
  have q := (initialized u v).next.write.1
  intro i hi
  have e := (q i hi).trans ((initialized u v).1 i hi).symm
  rw [write_eq,launch_eq,local_eq,← combine,atSite,atSite,
    show -46+(-6+i)=i-↑(52:Nat) by omega] at e
  simpa [front,run] using e

theorem fixed_tails :
    ∃ start period : Nat, 0 < period ∧ start + period ≤ 52+2^72 ∧
      ∀ u v : Bool,
        (∀ i : Int, i ≤ -(start:Int) →
          seed u v (i-period) = seed u v i ∧ seed u v i = seed false false i) ∧
        (∀ i : Int, 12 < i → seed u v i = false) := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (cycle false false) (by decide)
  change b ≤ 2^72 at le
  refine ⟨52+a,b-a,by omega,by omega,fun u v => ⟨?_,right u v⟩⟩
  intro i lo
  have first := (direct u v).2.2 i (by omega) (by omega)
  refine ⟨?_,first⟩
  rw [(direct u v).2.2 (i-↑(b-a)) (by omega) (by omega),first]
  have p := eq (-52-(a:Int)-i).toNat
  rw [show -(↑(52:Nat):Int)-a-↑(-52-(a:Int)-i).toNat=i by omega,
    show -(↑(52:Nat):Int)-b-↑(-52-(a:Int)-i).toNat=i-↑(b-a) by omega] at p
  exact p.symm

end Rule30.PhaseReader.Memory.Route.Cycle

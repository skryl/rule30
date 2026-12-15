import Rule30.QuickStopChimeStreamInput

/-! The full moving reader keeps the literal program at the
right end. The second reader uses the nearby copy. For the
first two commands every proposed parse and duration agrees. -/
namespace Rule30.Quick.Stop.Free.Port.Chime.Stream
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)

variable (s : Tape)

def clock := Port.Queue.mount (ready s) (outer s) (by unfold top;split <;> omega)
  0 1 (Binary.age 0 (tape s)) (by decide)
def near := Port.Queue.mount (Chime.ready s.b) (Chime.upper s.b) (by decide)
  36 1 (Binary.age 0 (tape s)) (Chime.returns s.b)

theorem loaded : Binary.Loaded (clock s) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (7:Nat).testBit i.val)=Fast.raw program := by decide
  apply Eq.trans _ h
  unfold Binary.table
  congr 1
  funext i
  rw [←outer s,show (clock s).d=top s by change top s+↑(0:Nat)=_;simp];rfl

theorem loadedNear : Binary.Loaded (near s) program := Chime.loaded s.b

theorem actual (n : Nat) : (clock s).row n=frame (start s) (2*n) := rfl

theorem raw (i : Nat) : Binary.Report (clock s) [0,2,3] 1 i 0 ↔
    target.marked (current s i) :=
  (Binary.markedStep (clock s) (p:=target) (loaded s) (Binary.start _ (w:=tape s) rfl) i).symm

theorem first :
    ¬Binary.Report (clock s) [0,2,3] 1 0 0 ∧
    (Binary.Report (clock s) [0,2,3] 1 1 0 ↔ s.b=true) ∧
    ((∃ i,Binary.Report (clock s) [0,2,3] 1 i 0) ↔ s.b=true) := by
  have z : Binary.Report (clock s) [0,2,3] 1 1 0 ↔ s.b=true := by
    rw [raw]
    exact ⟨fun h => Option.some.inj h.2,fun v => ⟨rfl,congrArg some v⟩⟩
  refine ⟨?_,z,?_,fun h => ⟨1,z.mpr h⟩⟩
  · rw [raw]
    exact fun h => Bool.false_ne_true (Option.some.inj h.2)
  rintro ⟨i,p⟩
  cases h : s.b
  · exact False.elim ((silent s h i).1 ((raw s i).mp p))
  rfl

theorem tick :
    time s 0=0 ∧ time s 1=6 ∧
    time s 2=if s.b then 10+96*2^(tail s).length else 18 := by
  have y (i : Nat) : time s i=2*(Binary.age i (current s i).tape-Binary.age 0 (tape s)) := rfl
  rw [y,y,y,(beginning s).1,(beginning s).2.1,(beginning s).2.2]
  refine ⟨by omega,?_,?_⟩
  · simp [tape,Binary.age,Binary.body];omega
  cases e : s.b
  · simp [tape,e,Binary.age,Binary.body];omega
  simp [tape,e,Binary.age,Binary.appended,Binary.body];omega

theorem timing (h : s.b=true) :
    (s.u=[] → time s 2=106) ∧ (s.u≠[] → 6154≤time s 2) := by
  rw [(tick s).2.2,if_pos h]
  constructor
  · intro e
    rw [tail,e];rfl
  intro e
  have l : 6≤(tail s).length := by
    rw [tail,length]
    cases a : s.u
    · contradiction
    simp [guard];omega
  have z : 64≤2^(tail s).length := Nat.pow_le_pow_right (by decide : 0<2) l
  omega

theorem early (i : Nat) (l : i≤2) : Flare.Focus.Path.live program (tape s) i := by
  intro j h
  change ¬CTS.halted (current s j)
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · exact fun e => List.cons_ne_nil _ _ (show (current s 0).tape=[] from e)
  exact fun e => List.cons_ne_nil _ _ (show (current s 1).tape=[] from e)

theorem close (n : Nat) (l : 79+4*n<4096) (i : Int) (g : i≤79) :
    frame (start s) (2*n) i=(near s).row n i := by
  rw [Clock.row,show (near s).P=2 from rfl]
  apply light_cone
  intro j _ h
  exact same _ (by omega)

theorem header (n : Nat) (l : 79+4*n<4096) :
    Binary.table (near s) 5 (frame (start s) (2*n))=[true,true,true,false,false] ∧
    Binary.table (clock s) 5 (frame (start s) (2*n))=[true,true,true,false,false] := by
  constructor
  · refine Eq.trans ?_ (show Binary.table (near s) 5 ((near s).row n)=_
      from Binary.read _ (loadedNear s) n)
    unfold Binary.table
    congr 1
    funext i
    apply close _ _ l
    rw [show (near s).d=75 from rfl];omega
  rw [←actual]
  exact Binary.read _ (loaded s) n

theorem parse (i : Nat) (h : i≤1) (j : Nat) (w : Word) :
    let x := frame (start s) (time s i)
    (Binary.parse (near s) 5 x j w=true ↔ i=j ∧ w=(current s i).tape) ∧
    (Binary.parse (clock s) 5 x j w=true ↔ i=j ∧ w=(current s i).tape) := by
  let n := Binary.elapsed program (tape s) i
  have g (c : Clock) (e : c.E=Binary.age 0 (tape s)) :
      Binary.parse c 5 (c.row n) j w=true ↔ i=j ∧ w=(current s i).tape := by
    obtain ⟨_,a,b⟩ := Binary.reaches e (early s i (by omega))
    exact Binary.parsed _ a b j w
  have l : 2*n≤6 := by
    change time s i≤6
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl
    · rw [(tick s).1];decide
    rw [(tick s).2.1];decide
  have y (r : Int) (v : r≤(near s).d) :
      frame (start s) (time s i) r=(near s).row n r :=
    close s n (by omega) r (by rw [show (near s).d=75 from rfl] at v;omega)
  constructor
  · refine Iff.trans ?_ (g (near s) rfl)
    rw [Binary.parse,Binary.parse,Clock.check,Clock.check,(near s).band,(near s).band]
    exact ⟨fun p r a b => (y r b).symm.trans (p r a b),fun p r a b => (y r b).trans (p r a b)⟩
  exact g (clock s) rfl

theorem commands {i : Nat} (h : Flare.Focus.Path.live program (tape s) (i+1)) :
    let x := frame (start s) (time s i)
    Binary.parse (clock s) 5 x i (current s i).tape=true ∧
    (∀ d,Binary.Move (clock s) [0,2,3] x d ↔ time s (i+1)=time s i+2*d) ∧
    time s i<time s (i+1) := by
  obtain ⟨_,p,t,l,r,y,_⟩ := Binary.move (loaded s) rfl h
  dsimp only
  rw [time,time,←actual,←y]
  exact ⟨p,fun d => (r d).trans (by omega),by omega⟩

theorem writers :
    let x := frame (start s) 6
    run (start s) 6 77=(!s.b) ∧ (near s).tap 2=71 ∧
    (∀ d,Binary.Move (near s) [0,2,3] x d ↔ time s 2=6+2*d) ∧
    (Binary.Mark (near s) [0,2,3] 1 x ↔ s.b=true) := by
  have a := commands s (early s 2 (by decide))
  rw [(tick s).2.1] at a
  have h := header s 3 (by decide)
  have p (j : Nat) (w : Word) := parse s 1 (by decide) j w
  simp only [(tick s).2.1,(beginning s).2.1] at p
  have c := close s 3 (by decide) 71 (by decide)
  change run (start s) 6 77=run (Chime.start s.b) 6 77 at c
  refine ⟨c.trans (writer s.b).2.1,(taps s.b).2.1,?_,?_⟩
  · intro d
    refine Iff.trans ?_ (a.2.1 d)
    unfold Binary.Move
    refine exists_congr fun k => exists_congr fun b => exists_congr fun v =>
      and_congr ((p k _).1.trans (p k _).2.symm) ?_
    change (d=Binary.wait (near s) [0,2,3] (frame (start s) (2*3)) k b v) ↔
      d=Binary.wait (clock s) [0,2,3] (frame (start s) (2*3)) k b v
    simp only [Binary.wait,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,
      show 2+3=5 from rfl,h.1,h.2]
  constructor
  · rintro ⟨j,w,_,g⟩
    exact (List.cons.inj (((p j _).1.mp g).2)).1.symm
  intro v
  exact ⟨1,tail s,rfl,(p 1 _).1.mpr ⟨rfl,by rw [v]⟩⟩

theorem completed :
    let x := frame (start s) (time s 2)
    ∀ j w,Binary.parse (clock s) 5 x j w=true ↔
      2=j ∧ w=tail s++(if s.b then [true,true] else []) := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=clock s) rfl (early s 2 (by decide))
  rw [←(beginning s).2.2]
  exact Binary.parsed _ e l

end Rule30.Quick.Stop.Free.Port.Chime.Stream

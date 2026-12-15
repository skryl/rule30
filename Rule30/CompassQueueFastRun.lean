import Rule30.CompassQueueFastTape

/-! An external observer for every cyclic table. It reads the actual
moving bands and the current program entry, then computes a wait.
Testing the physical alarm never calls this observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Pulse (Word)
open CTS (Program Config next halted initial)
open Plan (Target)
variable (c : Clock)

def wait (size len : Nat) (x : Row) (j : Nat) (b : Bool) (w : Word) :=
  skip j b+2^(limit (j+3) w)*(if b then 2*fetch size (c.table len x) j else 0)

def Move (size len : Nat) (x : Row) (t : Nat) :=
  ∃ j b w, c.parse x j (b::w)=true ∧ t=c.wait size len x j b w

def Mark (size mark : Nat) (x : Row) :=
  ∃ j w, j/3%size=mark ∧ c.parse x j (true::w)=true

def State {p : Program} (s : Config p) (n : Nat) :=
  ∃ j, s.phase=phase p j ∧ c.E+n=launch j s.tape

theorem start {p : Program} {w : Word} (e : c.E=launch 0 w) :
    c.State (initial p w) 0 := by
  refine ⟨0,?_,e⟩
  apply Fin.ext
  simp [initial,phase]

theorem duration {p : Program} (h : c.Enabled p) (n j : Nat) (b : Bool) (w : Word) :
    c.wait p.size (data p).length (c.row n) j b w=cost p j b w := by
  rw [wait,c.read h,retrieved,cost]
  cases b <;> simp [production,signals,body,twice]

theorem move {p : Program} (h : c.Enabled p) {n j : Nat} {b : Bool} {w : Word}
    (e : c.E+n=launch j (b::w)) (t : Nat) :
    c.Move p.size (data p).length (c.row n) t ↔ t=cost p j b w := by
  constructor
  · rintro ⟨k,a,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := (c.parsed e _ _).mp z
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact c.duration h ..
  rintro rfl
  exact ⟨j,b,w,(c.parsed e ..).mpr ⟨rfl,rfl⟩,(c.duration h ..).symm⟩

theorem transition {p : Program} (h : c.Enabled p) {s : Config p} {n : Nat}
    (a : c.State s n) :
    ((∃ t, c.Move p.size (data p).length (c.row n) t) ↔ ¬halted s) ∧
    ∀ t, c.Move p.size (data p).length (c.row n) t → 0<t ∧ c.State (next s) (n+t) := by
  obtain ⟨j,u,e⟩ := a
  cases s with
  | mk i w =>
    dsimp only at u e ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬c.Move p.size (data p).length (c.row n) t := by
        rintro ⟨k,b,w,z,_⟩
        have := ((c.parsed e ..).mp z).2
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(c.move h e _).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(c.move h e _).mp z]
      refine ⟨(crossed ..).1,j+3,?_,?_⟩
      · apply Fin.ext
        exact rotation p j
      rw [←Nat.add_assoc,e,(crossed ..).2]
      cases b <;> simp [next,production]

theorem mark {p : Target} {s : Config p.prog} {n : Nat} (a : c.State s n) :
    p.marked s ↔ c.Mark p.prog.size p.mark.val (c.row n) := by
  obtain ⟨j,g,e⟩ := a
  rw [Target.marked,g]
  constructor
  · rintro ⟨v,w⟩
    cases z : s.tape with
    | nil => rw [z] at w;contradiction
    | cons b r =>
      rw [z,List.head?_cons] at w
      have u := Option.some.inj w
      subst b
      exact ⟨j,r,congrArg Fin.val v,(c.parsed e ..).mpr ⟨rfl,z.symm⟩⟩
  rintro ⟨k,w,v,u⟩
  obtain ⟨rfl,z⟩ := (c.parsed e ..).mp u
  exact ⟨Fin.ext v,by rw [←z];rfl⟩

def Report (size len mark : Nat) : Nat → Nat → Prop
  | 0,n => c.Mark size mark (c.row n)
  | m+1,n => ∃ t, c.Move size len (c.row n) t ∧ Report size len mark m (n+t)

theorem markedStep {p : Target} (h : c.Enabled p.prog) {s : Config p.prog} {n : Nat}
    (a : c.State s n) (m : Nat) :
    p.marked (iterateSource next s m) ↔
      c.Report p.prog.size (data p.prog).length p.mark.val m n := by
  induction m generalizing s n with
  | zero => exact c.mark a
  | succ m ih =>
    obtain ⟨u,v⟩ := c.transition h a
    rw [Report,iterateSource]
    constructor
    · intro e
      obtain ⟨t,g⟩ := u.mpr (fun f => Queue.silent (p:=p) f (m+1) e)
      exact ⟨t,g,(ih (v t g).2).mp e⟩
    rintro ⟨t,g,z⟩
    exact (ih (v t g).2).mpr z

theorem observer {p : Target} (h : c.Enabled p.prog) {w : Word} (e : c.E=launch 0 w) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, c.Report p.prog.size (data p.prog).length p.mark.val m 0 :=
  exists_congr fun m => c.markedStep h (c.start e) m

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock

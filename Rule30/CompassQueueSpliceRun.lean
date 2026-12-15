import Rule30.CompassQueueSpliceExtend
import Rule30.CompassQueueMark

/-! The arbitrary cyclic table on the fixed upper header reads exactly
as before. The lower board can change with the input. The marked-one
criterion still uses the Queue observer and its unbounded bands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
open CTS (Program Config next halted initial)
open Plan (Target)
open Pulse (Word)
variable (s : Splice)

theorem table {p : Program} (q : s.q=panel p) (n : Nat) :
    Tally.stored (data p).length 1 (s.row n)=data p := by
  have g := s.q.geometry s.k
  have i : s.q.source= -2 := by rw [q];rfl
  have c : Tally.stored (data p).length 1 (s.row n)=
      Tally.stored (data p).length 1 (s.q.stream (s.E+n)) := by
    unfold Tally.stored
    congr 1
    funext a
    exact Ruler.same (s.preserved n) _ _ (by omega)
  rw [c,q]
  exact retained ..

def Enabled (p : Program) := s.E=0 ∧ s.q=panel p

def State {p : Program} (c : Config p) (x : Row) :=
  ∃ j, c.phase=phase p j ∧ x=s.deck j c.tape

def Move (size d : Nat) (x : Row) (t : Nat) :=
  ∃ j b a e, s.Pop x j (some b) a ∧
    s.Extend (s.q.after x a) (if b then Queue.read size d x j else 0) e ∧ t=a+e

theorem signal {p : Program} (q : s.q=panel p) (j : Nat) (b : Bool) (w : Word) :
    (if b then Queue.read p.size (data p).length (s.deck j (b::w)) j else 0)=
      signals (production p j b) := by
  rw [Queue.read,deck,s.table q,retrieved]
  cases b <;> simp [production,signals,body]

theorem move {p : Program} (h : s.Enabled p) (j : Nat) (b : Bool) (w : Word) (t : Nat) :
    s.Move p.size (data p).length (s.deck j (b::w)) t ↔ t=cost p j b w := by
  constructor
  · rintro ⟨i,c,a,e,u,v,rfl⟩
    obtain ⟨rfl,g,rfl⟩ := s.uniquePop h.1 u (s.symbol h.1 j b w)
    have k := Option.some.inj g
    subst c
    rw [s.signal h.2,s.advance,s.exactExtension h.1] at v
    rw [v];rfl
  rintro rfl
  refine ⟨j,b,skip j b,2^(limit (j+3) w)*body (production p j b),s.symbol h.1 ..,?_,rfl⟩
  rw [s.signal h.2,s.advance,s.exactExtension h.1]

theorem result (p : Program) (j : Nat) (b : Bool) (w : Word) :
    s.q.after (s.deck j (b::w)) (cost p j b w)=
      s.deck (j+3) (w++production p j b) := by
  rw [cost,s.q.plus,s.advance,s.appended]

theorem transition {p : Program} (h : s.Enabled p) {c : Config p} {x : Row}
    (a : s.State c x) :
    ((∃ t, s.Move p.size (data p).length x t) ↔ ¬halted c) ∧
    ∀ t, s.Move p.size (data p).length x t → 0<t ∧ s.State (next c) (s.q.after x t) := by
  obtain ⟨j,u,rfl⟩ := a
  cases c with
  | mk i w =>
    dsimp only at u ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬s.Move p.size (data p).length (s.deck j []) t := by
        rintro ⟨_,_,_,_,v,_⟩
        have := (s.uniquePop h.1 v (s.endMark h.1 j)).2.1
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(s.move h ..).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(s.move h ..).mp z,s.result]
      refine ⟨(crossed ..).1,j+3,?_,?_⟩
      · apply Fin.ext
        exact rotation p j
      cases b <;> simp [next,production]

def Mark (size mark : Nat) (x : Row) :=
  ∃ j t, j/3%size=mark ∧ s.Pop x j (some true) t

theorem mark {p : Target} (h : s.E=0) {c : Config p.prog} {x : Row}
    (a : s.State c x) : p.marked c ↔ s.Mark p.prog.size p.mark.val x := by
  obtain ⟨j,u,rfl⟩ := a
  rw [Target.marked,u]
  constructor
  · rintro ⟨g,v⟩
    cases e : c.tape with
    | nil => rw [e] at v;contradiction
    | cons b w =>
      rw [e,List.head?_cons] at v
      have f := Option.some.inj v
      subst b
      exact ⟨j,skip j true,congrArg Fin.val g,s.symbol h ..⟩
  rintro ⟨i,_,g,f⟩
  have r := s.unique _ f.1 (s.touched h j c.tape) h
  subst i
  refine ⟨Fin.ext g,?_⟩
  cases e : c.tape with
  | nil =>
    rw [e] at f
    have := (s.uniquePop h f (s.endMark h j)).2.1
    contradiction
  | cons b w =>
    rw [e] at f
    exact (s.uniquePop h f (s.symbol h j b w)).2.1.symm

def Report (size d mark : Nat) : Nat → Row → Prop
  | 0,x => s.Mark size mark x
  | m+1,x => ∃ t, s.Move size d x t ∧ Report size d mark m (s.q.after x t)

theorem markedStep {p : Target} (h : s.Enabled p.prog) {c : Config p.prog} {x : Row}
    (a : s.State c x) (m : Nat) :
    p.marked (iterateSource next c m) ↔
      s.Report p.prog.size (data p.prog).length p.mark.val m x := by
  induction m generalizing c x with
  | zero => exact s.mark h.1 a
  | succ m ih =>
    obtain ⟨u,v⟩ := s.transition h a
    rw [Report,iterateSource]
    constructor
    · intro e
      obtain ⟨t,g⟩ := u.mpr (fun f => Queue.silent (p:=p) f (m+1) e)
      exact ⟨t,g,(ih (v t g).2).mp e⟩
    rintro ⟨t,g,z⟩
    exact (ih (v t g).2).mpr z

theorem marked {p : Target} (h : s.Enabled p.prog) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m, s.Report p.prog.size (data p.prog).length p.mark.val m (s.deck 0 w) := by
  have a : s.State (initial p.prog w) (s.deck 0 w) := by
    refine ⟨0,?_,rfl⟩
    apply Fin.ext
    simp [initial,phase]
  exact exists_congr fun m => s.markedStep h a m

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice

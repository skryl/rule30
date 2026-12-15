import Rule30.HiddenTileHollySpanAlarm

/-! The first three admissions and the exact crossing of each freely
chosen older digit. The local test uses no turn index or length. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)

variable {x : Row} {a b c : Bool} {ds : Word} {k j : Nat}

theorem Loaded.write (g : Loaded x a b c ds) (k : Nat) :
    pin x k=control ds k (reg a b c ds k) := by
  rw [Ready.arrival g,Nat.zero_add];rfl

theorem Loaded.admits (g : Loaded x a b c ds) :
    pin x 0=a ∧ pin x 1=b ∧ pin x 2=c := by
  have z : reg a b c ds 0=triple a b (!c) := rfl
  rw [g.write,g.write,g.write,(first ds).1,(first ds).2.1,(first ds).2.2,
    z,(start a b c ds).1,(start a b c ds).2.1]
  simp [mixIn,(raw _ _ _).1]

theorem Loaded.keeps (g : Loaded x a b c ds) (j : Nat) (l : j≤ds.length) :
    head x (date j)=a ∧ waiting x (date j)=b ∧ pending x (date j)=c := by
  have h := Ready.digits g (date j)
  change head x (date j)=Hub.first (reg a b c ds (date j)) ∧
    waiting x (date j)=Hub.second (reg a b c ds (date j)) ∧
    pending x (date j)=Hub.third (reg a b c ds (date j)) at h
  rw [saved _ _ _ _ _ l,(raw a b c).1,(raw a b c).2.1,(raw a b c).2.2] at h
  exact h

theorem Loaded.crosses (g : Loaded x a b c ds) (l : j<ds.length) :
    (pin x (date j) ^^ head x (date j))=digit ds j ∧
    head x (date j+3)=(a ^^ digit ds j) ∧ waiting x (date j+3)=b ∧
    pending x (date j+3)=(!c) := by
  obtain ⟨r,s,u,_⟩ := settings l
  have q := saved a b c ds j (by omega)
  have e := Ready.three g (date j)
  rw [g.write,g.write,g.write,step a b c ds (date j+1),step a b c ds (date j),q,r,s,u,turn,turn] at e
  rw [e.1,e.2.1,e.2.2,g.write,r,q,(g.keeps j (by omega)).1]
  simp [mixIn,(raw _ _ _).1,Bool.xor_comm]

def cycle (q : Stage) : Value := [7,2,1,6,0,5][q.val]!

theorem loop (k : Nat) : tail (triple false true true) k=cycle (phase k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tail,ih,(reduce k).1]
    exact (by decide : ∀q : Stage,next (op q) (cycle q)=cycle (phase (q.val+1))) _

theorem result (a b c : Bool) (ds : Word) :
    (∃k,source a b c ds k=[]) ↔ ¬(a=false ∧ b=true ∧ c=true) := by
  constructor
  · rintro ⟨k,e⟩ ⟨rfl,rfl,rfl⟩
    have l : drain ds≤k := by
      exact Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u e)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [←empty,loop] at e
    exact (by decide : ∀q : Stage,cycle q≠4) _ e
  intro h
  refine ⟨drain ds+13,(empty _ _ _ _ _).mp ?_⟩
  exact (by decide +kernel : ∀u v w : Bool,¬(u=false ∧ v=true ∧ w=true) →
    tail (triple u v w) 13=4) _ _ _ h

theorem Loaded.exact (g : Loaded x a b c ds) :
    (∃t,alarm x t) ↔ ¬(a=false ∧ b=true ∧ c=true) := by
  rw [←g.halts]
  exact result a b c ds

theorem experiment (ds : Word) :
    ∃e : Encoding,∀a b c : Bool,
      let x := e.row [a,b,!c]
      Loaded x a b c ds ∧ (Halts CTS.next CTS.halted (CTS.initial rule (seed a b c ds)) ↔
        ∃t,alarm x t) ∧ ((∃t,alarm x t) ↔ ¬(a=false ∧ b=true ∧ c=true)) := by
  obtain ⟨e,f⟩ := periodic (cyclic ds)
  refine ⟨e,fun a b c => ?_⟩
  have g : Loaded (e.row [a,b,!c]) a b c ds := f _
  exact ⟨g,g.halts,g.exact⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Span

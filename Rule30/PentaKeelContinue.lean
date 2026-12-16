import Rule30.PentaKeelMovie

/-! Resume the same arithmetic and same sampling rule at any valid
appointment. A valid date describes an encrypted tape only after the
physical ray phase has been specified. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word)
open Sail (panel)
set_option Elab.async false

def Valid (u : Nat) (c : Job) : Prop :=
  decode u=c ∧ alarm u=done c ∧ ∃n,u=phase c+2^(c.r+1)*n

theorem valid (p : CTS.Program) (x : Row) (i : Nat) :
    Valid (walk p x i) (state p x i) := ⟨rfl,sane p x i⟩

variable {w : Word} {u : Nat} {R : Nat → Bool}

theorem atEdge {c : Job} {v : Nat} (a : Valid v c)
    (g : c.j=station w.length) : site v=edge w.length+↑(32*v) := by
  rw [site,a.1,g,station,edge,where_at]

theorem accepts {u v : Nat} {k n : Nat} {z : Word} (h : Signal w u R) (l : u≤v)
    (a : Valid v (issued w k z n)) :
    R v=mark (seed w+phase (issued w k z n)) (rank w.length) := by
  obtain ⟨i,y⟩ := a.2.2
  have g := atEdge (w:=w) a rfl
  rw [h _ l g,bit,g]
  change panel.after (panel.stream (seed w)) v (panel.tap (rank w.length))=_
  rw [panel.clock,y,←Nat.add_assoc,mark]
  exact panel.periodic _ _ _ _
    (panel.decreasing (by omega : rank w.length<rank w.length+1))

theorem head {u v : Nat} {k : Nat} {z : Word} {d : Bool}
    (h : Signal w u R) (l : u≤v) (a : Valid v (issued w k (d::z))) :
    R v=d := by
  have f : phase (issued w k (d::z))=
      slot (rank w.length) k+2^rank w.length*(d ^^ key w k).toNat := rfl
  rw [accepts h l a,f,mark,←Nat.add_assoc,panel.stride]
  change (key w k ^^ decide ((d ^^ key w k).toNat%2=1))=d
  cases d <;> cases key w k <;> decide

theorem mask {u v : Nat} {k n : Nat} {z : Word}
    (h : Signal w u R) (l : u≤v) (a : Valid v (issued w k z (n+1))) :
    R v=key w (k+z.length) := by
  have f : phase (issued w k z (n+1))=
      slot (rank w.length) (k+(cipher w k z).length) := rfl
  rw [accepts h l a,f,countCipher]
  rfl

variable (p : CTS.Program)
local notation "F" => follow p R u

theorem following (R : Nat → Bool) (u i : Nat) : u≤follow p R u i := by
  induction i with
  | zero => rw [follow];exact Nat.le_refl _
  | succ i ih =>
    rw [follow]
    cases h : alarm (follow p R u i)
    · exact Nat.le_trans ih (Nat.le_of_lt (causal p _ _ h).1)
    simp [step,h,ih]

theorem advanceOn {c : Job} {i : Nat} (a : Valid (F i) c) (l : done c=false) :
    Valid (F (i+1)) (action p c (R (F i))) := by
  rw [follow]
  change Valid (step p _ _) _
  rw [step,a.1,a.2.1,l]
  exact ⟨read ..,leading ..,aligned ..⟩

theorem quietOn {i n : Nat} (l : i≤n) (d : alarm (F n)=false) :
    alarm (F i)=false := by
  induction n with
  | zero => rwa [show i=0 by omega]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact d
    apply ih (by omega)
    cases a : alarm (F n)
    · rfl
    rw [follow] at d
    simp [step,a] at d

theorem popOn (h : Signal w u R) {i k : Nat} {d : Bool} {v : Word}
    (a : Valid (F i) (issued w k (d::v))) :
    Valid (F (i+1)) (issued w (k+1) v (Veil.issue p k d).length) := by
  have e := advanceOn p a rfl
  rw [head h (following ..) a] at e
  exact e

theorem writeOn (h : Signal w u R) {i k n : Nat} {v : Word}
    (a : Valid (F i) (issued w k v (n+1))) :
    Valid (F (i+1)) (issued w k (v++[appendBit p k (n+1)]) n) := by
  have e := advanceOn p a (by simp [done,issued,service])
  rw [mask h (following ..) a] at e
  rw [issued,append]
  exact e

end Rule30.Penta.Keel

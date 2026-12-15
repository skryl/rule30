import Rule30.DoubleTapeTritClock

/-! After the conditional transfer the same physical PC runs a
synchronized script of arbitrary ternary maps. A finite script
terminates with the last delimiter, then stays silent. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
open Ruler Routing.Op Receiver.Wave.Dispatch
set_option Elab.async false

def script (P : Three.Program) : Option Nat → Row
  | none => Three.tape (Three.Sync.stream P) 0
  | some n => Three.Finish.load (Three.Sync.stream P) 0 (8*n+1)

def valid (h : Option Nat) (i : Nat) := ∀ n, h=some n → i≤n

variable {x : Row} {P : Three.Program} {h : Option Nat}
variable {p q u : Bool} {a : PC} {t i : Nat}

theorem start (l : Three.Down x (script P h)) (m : Three.Mode x a) :
    Three.Drive x 0 := by
  have first := ((Three.Sync.delimiter P 0).mpr (by decide)).1
  cases h with
  | none =>
    have v : Three.Live x (Three.Sync.stream P) 0 a := ⟨l,m⟩
    rw [←first]
    exact v.lower.drive
  | some n =>
    rw [script,Three.Finish.load,first] at l
    exact l.drive

theorem read (l : Three.Down x (script P h)) (m : Three.Mode x a) (hi : valid h i) :
    Three.read (run x (3232*i))=Three.eval P a i := by
  cases h with
  | none =>
    have v : Three.Live x (Three.Sync.stream P) 0 a := ⟨l,m⟩
    have e := (v.advance (8*i)).2.readout
    rwa [Three.Sync.state_eq,show 404*(8*i)=3232*i by omega] at e
  | some n => exact (Three.Finish.sample (p:=P) l m (hi n rfl)).readout

theorem detect (l : Three.Down x (script P h)) (m : Three.Mode x a) (z : PC) (t : Nat) :
    (Three.bell z).fires (run x t) ↔ ∃ i, valid h i ∧ t=3232*i ∧ Three.eval P a i=z := by
  cases h with
  | none =>
    have v : Three.Live x (Three.Sync.stream P) 0 a := ⟨l,m⟩
    simp [Three.Sync.exact_time v,valid]
  | some n =>
    rw [Three.Finish.continued (p:=P) (n:=n) l m]
    simp [valid]

theorem Hit.clock (f : Hit x (script P h) p a q u) (z : PC) (t : Nat) :
    (Three.bell z).fires (run x t) ↔
      ∃ i, valid h i ∧ t=404+3232*i ∧ Three.eval P (apply p a q) i=z := by
  obtain ⟨l,m⟩ := f.send
  by_cases early : t<404
  · apply iff_of_false _ (by rintro ⟨_,_,_,_⟩;omega)
    rw [Three.bell.hit,Three.alarm.hit]
    exact fun e => f.quiet (start l m) early e.2.1
  rw [show t=404+(t-404) by omega,run_add,detect l m]
  exact exists_congr (fun _ => and_congr Iff.rfl (and_congr (by omega) Iff.rfl))

def edit (x : Row) (p : Bool) (a : PC) : Row := fun i =>
  if i= -1 then p else if i= -8 then decide (a≠1) else
  if i= -7 then decide (a≠2) else x i

theorem Hit.edit {y : Row} (f : Hit x y p a q u) (v : Bool) (b : PC) :
    Hit (Trit.edit x v b) y v b q u := by
  constructor
  · intro j hi
    by_cases lo : j< -16
    · rw [Trit.edit,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        f.1 _ hi,feed,feed,if_pos lo,if_pos lo]
    have e (i : Fin 16) (p v : Bool) (a b : PC) :
        (if i.val=15 then v else if i.val=8 then decide (b≠1) else
          if i.val=9 then decide (b≠2) else (code p a).testBit i.val)=(code v b).testBit i.val :=
      by decide +revert +kernel
    rw [Trit.edit,f.1 _ hi,feed,feed,if_neg lo,if_neg lo,←e ⟨(j+16).toNat,by omega⟩ p v a b]
    dsimp only
    simp only [show (j+16).toNat=15 ↔ j= -1 by omega,
      show (j+16).toNat=8 ↔ j= -8 by omega,show (j+16).toNat=9 ↔ j= -7 by omega]
  intro j hi
  rw [Trit.edit,if_neg (by omega),if_neg (by omega),if_neg (by omega),f.2 j hi]

theorem Hit.opcode {y : Row} (f : Hit x y p a q u) :
    Hit (Recurrent.toggle x (-1)) y (!p) a q u := by
  have e : Recurrent.toggle x (-1)=Trit.edit x (!p) a := by
    funext i
    rw [Recurrent.toggle,Trit.edit]
    split
    · subst i;rw [f.read.1]
    split
    · subst i;exact f.read.2.1
    split
    · subst i;exact f.read.2.2.1
    rfl
  rw [e]
  exact f.edit _ _

theorem Hit.control {y : Row} (f : Hit x y p 0 q u) :
    Hit (Recurrent.toggle x (-8)) y p 1 q u ∧ Hit (Recurrent.toggle x (-7)) y p 2 q u := by
  have e (b : Bool) : Recurrent.toggle x (if b then -7 else -8)=Trit.edit x p (if b then 2 else 1) := by
    funext i
    by_cases a : i= -1
    · subst i;cases b <;> simp [Recurrent.toggle,Trit.edit,f.read.1]
    by_cases g : i= -8
    · subst i;cases b <;> simp [Recurrent.toggle,Trit.edit,f.read.2.1]
    by_cases k : i= -7
    · subst i;cases b <;> simp [Recurrent.toggle,Trit.edit,f.read.2.2.1]
    cases b <;> simp [Recurrent.toggle,Trit.edit,a,g,k]
  have a := e false
  have b := e true
  simp only [Bool.false_eq_true,↓reduceIte] at a b
  rw [a,b]
  exact ⟨f.edit _ _,f.edit _ _⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit

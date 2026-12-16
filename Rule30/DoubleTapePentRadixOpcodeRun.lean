import Rule30.DoubleTapePentRadixOpcodeTurn

/-! Every output word drives the next scan. In particular the
leading output digit selects a complete 19-bit command. An isolated
change of the digit changes which western command is installed. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode
open Hub (first second third replace)
open Seven (Script)
open Three (word)
open Fir (view)

def stream (p : Script) : Station.Program := fun n => control (p n)
def Ready (x : Row) (p : Script) (n : Nat) (i : Value) :=
  Station.Ready x (stream p) n i
def send (x : Row) (b : Bool) := replace (run x 65778) 1742 b
def setFirst (i : Value) (b : Bool) := word i b (second i) (third i)
def west (p : Script) (n : Nat) (b : Bool) :=
  batch (key b::trail) (nextTape (p n) (Station.deck (stream p) (n+1)))

variable {x y : Row} {p : Script} {i : Value} {n : Nat}

theorem Ready.round (g : Ready x p n i) :
    Round x i (p n) (Station.deck (stream p) (n+1)) := by
  have h := Station.Ready.round (p:=stream p) (n:=n) (x:=x) (i:=i) g
  rw [show stream p n=control (p n) by rfl] at h
  exact h

theorem Ready.next (g : Ready x p n i) :
    Ready (run x period) p (n+1) (Seven.update (p n) i) := Station.Ready.advance g

theorem Ready.command (g : Ready x p n i) (b : Bool) :
    Ready (run (changed x b) 9048) p (n+1) (Seven.update (p n) (action i b)) :=
  g.round.execute b

theorem Ready.link (g : Ready x p n i) :
    run x 65778 1742=run x (period+60489) 4175 ∧
    run x 67104 1130=run x (period+61800) 3578 ∧
    run x 68430 518=run x (period+63126) 2966 := by
  have a := g.round.output.pins
  rw [Seven.Display,←run_add,←run_add] at a
  have b := g.next.round
  rw [run_add,run_add,run_add]
  have e := b.wait.last.value
  have u := b.wait.value
  rw [←run_add] at e
  rw [(Seven.rotated _).1] at u
  rw [(Seven.rotated _).2.1] at e
  exact ⟨a.1.trans b.high.symm,a.2.1.trans u.symm,a.2.2.trans e.symm⟩

theorem Ready.issued (g : Ready x p n i) :
    Routing.Op.LeftEq (view (run x (period+60489)) 4176) (west p (n+1) (run x 65778 1742)) ∧
    Command (run x (period+60489)) (run x 65778 1742) := by
  rw [g.link.1,run_add,g.next.round.high]
  exact ⟨g.next.round.active.installed,g.next.round.command⟩

theorem firstOnly {z : Int} (g : Seven.Trio x z y i) (b : Bool) :
    Seven.transfer x z b (second i) (third i)=run (replace x z b) 2652 := by
  have u : first (Hub.shift i b)=second i ∧
      first (Hub.shift (Hub.shift i b) (second i))=third i :=
    (by decide : ∀j : Value, ∀a : Bool,first (Hub.shift j a)=second j ∧
      first (Hub.shift (Hub.shift j a) (second j))=third j) i b
  have q := (g.next b).same
  have r := (g.last b (second i)).same
  rw [u.1] at q
  rw [u.2] at r
  rw [Seven.transfer,r,Seven.pairRow,Seven.hop,q,Seven.hop,←run_add]

theorem Ready.send (g : Ready x p n i) (b : Bool) :
    Ready (run (Opcode.send x b) 3759) p (n+1) (setFirst (Seven.update (p n) i) b) := by
  have a := g.round.output
  let j := Seven.update (p n) i
  have u := Seven.Released.close (a.write b (second j) (third j))
  rw [firstOnly a b,←run_add] at u
  exact u

theorem Ready.fresh (g : Ready x p n i) (b : Bool) :
    let z := run (Opcode.send x b) (3759+60489)
    Routing.Op.LeftEq (view z 4176) (west p (n+1) b) ∧ Command z b := by
  have r := (g.send b).round
  have h := r.active.installed
  have c := r.command
  have e : first (setFirst (Seven.update (p n) i) b)=b := (Three.word_digits _ _ _ _).1
  rw [e] at h c
  dsimp only
  rw [run_add]
  exact ⟨h,c⟩

theorem paired (i : Value) (b : Bool) (h : third i=false) : action i b=setFirst i b :=
  (by decide : ∀j : Value, ∀v : Bool,third j=false → action j v=setFirst j v) i b h

theorem Ready.matched (g : Ready x p n i) (q : third (Seven.update (p n) i)=false)
    (b : Bool) (t : Nat) :
    let a := run (Opcode.send x b) (3759+period)
    let c := run (changed (run x period) b) 9048
    run a t sensor=run c t sensor ∧
    (detector.fires (run a t) ↔ detector.fires (run c t)) := by
  have h := (g.send b).next
  have r := g.next.command b
  rw [paired _ b q] at r
  dsimp only
  rw [run_add _ 3759]
  constructor
  · apply Decidable.byContradiction
    intro a
    exact ((Station.Ready.compare h r t).mp a).2 rfl
  rw [Station.Ready.spatial h,Station.Ready.spatial r]

end Rule30.HiddenTile.Holly.Home.Radix.Opcode

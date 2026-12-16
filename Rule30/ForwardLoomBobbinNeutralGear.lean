import Rule30.ForwardLoomBobbinNeutralBound
import Rule30.ForwardLoomBobbinNeutralCheck

/-! At every cut in every Gear plate an indefinitely quiet insertion
has constant length. Even its initial contents must be a single
repeated residue. The cut may change position on each new plate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
open Action (act below)
set_option Elab.async false

variable {i : Index} {x y w : Tape}

def Keeps (i : Index) (x w : Tape) := ∀n, Quiet (act x (route i n)) w

theorem ten (e : x++y=row i) (h : Quiet (act x (route i 10)) w) :
    ∃d : Digit,d.val<3 ∧ w=List.replicate w.length d := by
  have z := plates i
  rw [←e] at z
  exact mono (p:=(send (phi i) x).write)
    (s:=act (send (phi i) x).ones (route (i+1) 9)) h (cut z)

theorem Keeps.next (h : Keeps i x w) :
    Keeps (i+1) (send (phi i) x).ones (send (send (phi i) x).write w).ones := by
  intro n
  have g := h (n+1)
  rw [route,Action.act,Quiet] at g
  exact g.2.2

theorem nextCut (e : x++y=row i) :
    (send (phi i) x).ones ++ (send (send (phi i) x).write y).ones=row (i+1) := by
  have r := (Gear.raw i).once
  rw [←e,send.append] at r
  exact congrArg State.ones r

theorem fixedLength (e : x++y=row i) (h : Keeps i x w) (n : Nat) :
    (below w (act x (route i n))).length=w.length := by
  induction n generalizing i x y w with
  | zero => rfl
  | succ n ih =>
    rw [route,Action.act,below,ih (nextCut e) h.next]
    obtain ⟨d,l,a⟩ := ten e (h 10)
    exact (congrArg (fun v => (send (send (phi i) x).write v).ones.length) a).trans
      (unitLength _ _ _ l)

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral

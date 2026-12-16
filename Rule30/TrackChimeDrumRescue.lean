import Rule30.TrackChimeDrumCopies

/-! A later triple can drive the actual next opening in the controller.
Every consumed sample interval replaces equal time in the fixed wait. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 300000

variable (p : CTS.Program) (w : Word)

def rescue (d : Device p) (j : Fin 128) : Device p :=
  let r := retry p d j
  let v := stretch (work r.answer-4*j.val) r.q r.world
  let u := write (send (p.rules d.mode) r.answer) d.u v.2
  ⟨rotate p d.mode,v.1,u.1,u.2⟩

def series (choice : Nat → Fin 128) : Nat → Device p
  | 0 => start p w
  | i+1 => rescue p (series choice i) (choice i)

theorem same (d : Device p) (j : Fin 128)
    (h : (retry p d j).answer=(observe p d).answer) :
    rescue p d j=advance p d := by
  rw [driven]
  simp only [rescue,h,stretch,total,timed,if_true,Nat.zero_add,written,plus]
  have f (a : Option Bool) : 510≤work a := by
    cases a with
    | none => decide
    | some b => cases b <;> decide
  have e (a : Option Bool) :
      14+4*j.val+2+2+(work a-4*j.val)+1=18+(work a+1) := by
    have := f a
    omega
  have k (a : Option Bool) := congrArg (fun n => n*d.q) (e a)
  simp only [Nat.add_mul] at k
  have l := k (observe p d).answer
  simp only [retry,total,plus,Nat.add_mul,Nat.one_mul] at l ⊢
  congr 2
  omega

theorem maintained (choice : Nat → Fin 128) (i : Nat) :
    series p w choice i=cycle p (start p w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [series,ih,cycle]
    exact same p _ _ (sufficient p w i (choice i))

def reply (choice : Nat → Fin 128) (i : Nat) :=
  retry p (series p w choice i) (choice i)

theorem reads (choice : Nat → Fin 128) (i : Nat) :
    (reply p w choice i).answer=(line p w i).head? := by
  rw [reply,maintained,captured]

theorem received (choice : Nat → Fin 128) (i : Nat) :
    (reply p w choice i).first≠bit (reply p w choice i).world ↔ line p w i=[] := by
  rw [change,reads]
  cases line p w i <;> simp

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem restored (choice : Nat → Fin 128) :
    (∃i,let a := reply Penta.Fixed.source (Penta.Fixed.input q s) choice i
        a.first≠bit a.world) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun i => received Penta.Fixed.source (Penta.Fixed.input q s) choice i

end Rule30.TrackChime.Drum

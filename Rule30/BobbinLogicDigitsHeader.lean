import Rule30.BobbinLogicDigitsStep

/-! A uniform, self-delimiting header on the actual FIFO at each completed
command. Both registers are fresh writes. The prefix before the two
registers depends on neither source table, input nor command budget. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
open Reel (ticks)
set_option Elab.async false

def mark : Tape := [3,3,3,3,3]
def interval := discard ++ zeros 72
def prefixWord := translate (flat 110) interval
def footer := translate interval (flat 110)

def headerData : Form := .join (.join .head (.literal mark)) (.join .size (.literal mark))
def header := frame interval interval headerData

def image (w : Word) (u : Tape) :=
  prefixWord ++ (ticks 0 (first w) ++ mark ++ (ticks 0 (place w) ++ mark)) ++ footer ++ u

theorem display (w : Word) (f : Form) :
    eval w (.join header f) = image w (eval w f) := rfl

theorem mark_ok : Sends discard mark discard [] := by
  apply Reel.sound
  decide +kernel

theorem clear (w : Word) : Sends (flat 110) (eval w header) (flat 110) [] := by
  have h := ((clear_all (first w)).join mark_ok).join ((clear_all (place w)).join mark_ok)
  have g : Sends interval (eval w headerData) interval [] :=
    h.thenRun (Sends.empty (zeros 72))
  exact frame_ok (f:=headerData) rfl g

theorem pulse_inj (m n : Nat) (u v : Tape)
    (h : ticks 0 m ++ mark ++ u = ticks 0 n ++ mark ++ v) : m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl, List.append_cancel_left (as:=mark) h⟩
    | succ n =>
      exact ((show (3 : Digit) ≠ 0 by decide) (congrArg (fun w => w.headD 0) h)).elim
  | succ m ih =>
    cases n with
    | zero =>
      exact ((show (0 : Digit) ≠ 3 by decide) (congrArg (fun w => w.headD 0) h)).elim
    | succ n =>
      have e : 0 :: (ticks 0 m ++ mark ++ u) = 0 :: (ticks 0 n ++ mark ++ v) := h
      obtain ⟨a,b⟩ := ih n (List.cons.inj e).2
      exact ⟨congrArg Nat.succ a,b⟩

theorem unique {u v : Word} {s t : Tape} (h : image u s = image v t) : u = v ∧ s = t := by
  have d (w : Word) (a : Tape) :
      image w a = prefixWord ++ (ticks 0 (first w) ++ mark ++
        (ticks 0 (place w) ++ mark ++ (footer ++ a))) := by
    simp only [image,List.append_assoc]
  rw [d,d] at h
  obtain ⟨e,f⟩ := pulse_inj _ _ _ _ (List.append_cancel_left h)
  obtain ⟨_,k⟩ := pulse_inj _ _ _ _ f
  exact ⟨injective e,List.append_cancel_left k⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary

import Rule30.BobbinLogicDialSource

/-! A selected prefix can retain the entire generated count. The extra
generator uses the same two operands as each selector and a different
last write phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Drift (Sends flat)
open Action (act below)
set_option Elab.async false

def enter := flat 31 ++ [4,3,3,3]
def exit (q : Digit) := flat 31 ++ [3,3,3,q]

theorem post (c : Menu) (N : Nat) :
    Sends enter (material N (table c)) (exit (c (phase N)).write) (c (phase N)).ones := by
  have a := (constant_ok [3,3,3,3] N).join (stream_ok (width (command c)) (command c) N)
  have b : Sends [4,3,3] [3,3,3,3] [3,3,3] [] := by apply sound; decide +kernel
  have h := b.join (pad_ok (fits (command c) (phase N)))
  rw [List.nil_append] at h
  exact (a.thenRun h).thenRun (Sends.row (Exact.unlock 3 (c (phase N))))

def keep (d : Digit) : Tape := List.replicate 34 0 ++ [d]
def start (d : Digit) := Drift.convert (exit 4) (keep d) []
def finish (d : Digit) := Drift.convert (keep d) (exit 4) []
def tail (d : Digit) (N : Nat) := start d ++ ticks 0 N ++ finish d

theorem held (d : Digit) (N : Nat) :
    Sends (exit 4) (tail d N) (exit 4) (ticks d N) := by
  have a : Sends (keep d) [0] (keep d) [d] := by
    apply sound
    decide +revert +kernel
  have l : (exit 4).length = (keep d).length := rfl
  have h := ((Drift.realizes _ _ [] l).join (copies a N)).join
    (Drift.realizes _ _ [] l.symm)
  rw [List.nil_append,List.append_nil] at h
  exact h

def prefixes (c : Digit → Tape) : Menu := fun p => ⟨4,c p⟩

theorem extended (c : Digit → Tape) (d : Digit) (N : Nat) :
    turns ⟨4,material N (table (prefixes c)) ++ tail d N⟩ 35 =
      ⟨4,c (phase N) ++ ticks d N⟩ := by
  have h := (post (prefixes c) N).join (held d N)
  rw [show 35 = enter.length by rfl,Scale.closes (q:=4) (by rw [h.1]; rfl),h.2]
  rfl

def saved (r m n : Nat) (d : Digit) :=
  Drift.deposit (6*r+49) (start d) ++ (offer r 4 [] m n).ones ++
  Drift.deposit (6*r+49) (finish d)

theorem saved_ok (r m n : Nat) (d : Digit) :
    Sends (flat (6*r+49)) (saved r m n d) (flat (6*r+49)) (tail d (total r m n)) := by
  have x : Sends [4] [2] [4] [0] := by apply sound; decide +kernel
  have e := (combine r m n).thenRun (copies x _)
  have h := ((front_ok (sourcePath r 4) []).join e).join (rear_ok (exitPath r 4))
  rw [show (sourcePath r 4).length = 6*r+49 by
        rw [sourcePath,List.length_append,List.length_append,clock_size]; rfl,
      show (exitPath r 4).length = 6*r+49 by
        rw [exitPath,List.length_append,List.length_append,clock_size]; rfl,
      List.nil_append,List.append_nil] at h
  exact ((Drift.deposit_ok _ (start d)).join h).join (Drift.deposit_ok _ (finish d))

def running (r : Nat) (c : Digit → Tape) (d : Digit) (m n : Nat) :=
  tape r (prefixes c) m n ++ saved r m n d

def carry (r : Nat) (c : Digit → Tape) (d : Digit) (m n : Nat) :=
  Spool.input (running r c d m n)

theorem retain (r : Nat) (c : Digit → Tape) (d : Digit) (m n : Nat) :
    Spool.tape (carry r c d m n) (6*r+84) =
      ⟨4,c (phase (total r m n)) ++ ticks d (total r m n)⟩ := by
  have h := (prepare r m n (table (prefixes c))).join (saved_ok r m n d)
  rw [carry,Spool.launch,show 6*r+84 = 6*r+49+35 by omega,turns.add,
    running,tape,Spool.held h.1,←Drift.flat,h.2,extended]

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial

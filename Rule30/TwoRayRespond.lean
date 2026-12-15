import Rule30.TwoRayRepair

/-!
One transition procedure for a genuine Rule 30 answer and either
forced answer. All observations for dispatch, including the previous
operands and the stored table, use only the live post-test board.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler Transit.Front
open Stored (room)
variable {m : Nat}

def choose (p : Table m) (c : State m) (v : Bool) : State m :=
  { step p c with pc := branch c.pc (p c.pc) v }

def Board.order (s : Board) (p : Table m) (v : Bool) :=
  let q := branch (s.pc m) (p (s.pc m)) v
  Stored.insert p (pack p q (s.out p true) (s.out p false))

def Board.pause (z : Board) :=
  let s := z.prior
  let p := ROM.decode s.memory s.labels
  1+find z.row 1 z.tap 0 1 (s.order p (z.row 5)) (s.span p)

def Board.respond (z : Board) := z.after z.pause

variable {s : Board} {p : Table m} {c : State m}

theorem Ready.order (h : Ready s p c) (v : Bool) :
    s.order p v=Stored.insert p (code p (choose p c v)) := by
  rw [Board.order,h.pc,h.out,h.out]
  rfl

theorem Ready.pause (h : Ready s p c) (v : Bool) :
    let z := s.reply v
    z.pause=1+find z.row 1 z.tap 0 1
      (Stored.insert p (code p (choose p c v))) (room (choose p c v)) := by
  dsimp only
  rw [Board.pause,h.prior]
  rw [h.labels,ROM.recover h.rom,Board.reply_at,h.order,h.span]
  rfl

theorem Ready.limit (h : Ready s p c) (v : Bool) :
    0<(s.reply v).pause ∧ (s.reply v).pause≤2^room (choose p c v) := by
  have b := ((h.reply v).rays.finds 0 1 (room (choose p c v))
    (Stored.insert p (code p (choose p c v)))).1
  rw [h.pause]
  omega

theorem Ready.respond (h : Ready s p c) (v : Bool) :
    Ready (s.reply v).respond p (choose p c v) := by
  have b := h.reply v
  refine ⟨b.after _,fun i l => ?_⟩
  rw [Board.respond,Board.read,b.stable,h.pause]
  simpa only [Board.after,sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using
    (b.rays.finds 0 1 (room (choose p c v)) (Stored.insert p (code p (choose p c v)))).2 i l

theorem Ready.follow (h : Ready s p c) (v : Bool) (n : Nat) :
    Ready (iterateSource Board.advance (s.reply v).respond n) p
      (iterateSource (step p) (choose p c v) n) :=
  (h.respond v).trajectory n

theorem Ready.accepts (h : Ready s p c) (v : Bool) :
    let z := s.reply v
    Halts (step p) (stopped p) (choose p c v) ↔
      ∃ n, frame z.row (z.pause+z.respond.clock n) (z.tap 6)=true := by
  dsimp only
  rw [(h.respond v).correct]
  apply exists_congr
  intro n
  rw [add,Board.respond,(h.reply v).stable]
  rfl

theorem Ready.normal (h : Ready s p c) : choose p c (answer s.row)=step p c := by
  have a := h.next
  rw [Board.next,h.pc] at a
  rw [choose,a]

theorem Calibrated.found (h : Calibrated s) (w : Tape) (n : Nat) :
    find (s.after 14).row 1 (s.after 14).tap 0 1 w n=s.wait w n := by
  unfold Board.wait
  rw [h.stable]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [find,ih,find]
    simp only [sample,Board.after,← Ruler.add,← Nat.add_assoc]

theorem Ready.duration (h : Ready s p c) : 14+(s.after 14).pause=s.delay := by
  rw [← s.normal,h.pause,h.normal,s.normal,h.found,h.delay,← Nat.add_assoc]

theorem Ready.same (h : Ready s p c) : (s.after 14).respond=s.advance := by
  rw [Board.respond,Board.advance,← h.duration,Board.after,Board.after,Board.after,add]
  congr 1
  dsimp only
  omega

end Rule30.Two.Ray.Field

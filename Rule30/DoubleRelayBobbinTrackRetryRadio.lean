import Rule30.DoubleRelayBobbinTrackRetryVeto
import Rule30.DoubleRelayBobbinTrackRetryAnswer

/-! The launch choices below use a chronological reader and no
predicted queue state. They succeed exactly on actual empty visits.
All three tests start after the last sample of the chosen visit.
The receiver columns are fixed during a flight, not across flights. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Reader (Plans)
set_option Elab.async false

def round (s : Plans) (d : Nat) (x : Row) (m n : Nat) :=
  Reader.delay s.work (Reader.offset s d x m) n

def Open (s : Plans) (size d : Nat) (x : Row) (n t L : Nat) :=
  ∃m,Reader.measure s d x m=some m ∧
    t=(Reader.cursor s size d x m n).nominal ∧ L=round s d x m n

def localRead (s : Plans) (size d : Nat) (x : Row) (n r k a : Nat) :=
  let q := Queue.board d x
  ∃t L, Open s size d x n t L ∧
    twin q (3*n) x (origin q (3*n) (r+1) (L+1+k) t) a

def farRead (s : Plans) (size d : Nat) (x : Row) (n r k : Nat) :=
  let q := Queue.board d x
  let u := q.distance (3*n+2)+r
  ∃t L, Open s size d x n t L ∧
    flight q x (origin q (3*n) (2*u) (L+1+k) t) u

def diagonalRead (s : Plans) (size d : Nat) (x : Row) (n k : Nat) :=
  let q := Queue.board d x
  ∃t L, Open s size d x n t L ∧
    Holds (Ruler.frame x (vetoTime q (3*n) t (L+1+k))) (q.tap (3*n+2)) (hold q (3*n))

theorem after_read (q : Queue.Panel) (j t L r k : Nat) :
    Reader.finish q j t L<vetoTime q j t (L+1+k) ∧
    vetoTime q j t (L+1+k)<origin q j r (L+1+k) t := by
  refine ⟨?_,before q j t _ r _ (Nat.le_refl _)⟩
  rw [Reader.finish,vetoTime,Nat.pow_add,show (2:Nat)^3=8 by rfl,
    Nat.mul_assoc (2^j),←Nat.mul_add]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) (q.e.positive q.i)) _

variable (s : Plans) (p : CTS.Program) (w : Word) (n : Nat)
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "Q" => Queue.panel p
local notation "C" => CTS.initial p w

theorem opened (t L : Nat) :
    Open s p.size D X n t L ↔
    t=elapsed p w n ∧ L=round s D X w.length n := by
  constructor
  · rintro ⟨m,h,a,b⟩
    rw [Reader.measured] at h
    split at h
    · have := Option.some.inj h
      subst m
      rw [Reader.cursor_at] at a
      exact ⟨a,b⟩
    contradiction
  rintro ⟨a,b⟩
  exact ⟨w.length,by rw [Reader.measured,if_pos (Nat.le_refl _)],
    by rw [Reader.cursor_at];exact a,b⟩

theorem local_exact (r k a : Nat) (u : a≤n) :
    localRead s p.size D X n r k a ↔ CTS.halted (iterateSource CTS.next C n) := by
  have l : a<(Q).distance (3*n+1)/2 := by have := distance Q (3*n+1);omega
  simp only [localRead,(Queue.fixedClock (Queue.ready p w)).1,opened,
    and_assoc,exists_and_left,exists_eq_left]
  exact lab_twin (arrival p w n) _ _ _ l

theorem far_exact (r k : Nat) :
    farRead s p.size D X n r k ↔ CTS.halted (iterateSource CTS.next C n) := by
  simp only [farRead,(Queue.fixedClock (Queue.ready p w)).1,opened,
    and_assoc,exists_and_left,exists_eq_left]
  exact lab_flight (arrival p w n) _ _ (by omega)

theorem diagonal_exact (k : Nat) :
    diagonalRead s p.size D X n k ↔ CTS.halted (iterateSource CTS.next C n) := by
  simp only [diagonalRead,(Queue.fixedClock (Queue.ready p w)).1,opened,
    and_assoc,exists_and_left,exists_eq_left]
  rw [vetoTime,Ruler.add,arrival]
  exact diagonal _ _ _ _

inductive Mode where
  | twin (arm : Nat)
  | flight (extra : Nat)
  | diagonal

def report (s : Plans) (size d : Nat) (x : Row) (n r k : Nat) : Mode → Prop
  | .twin a => localRead s size d x n r k (min n a)
  | .flight extra => farRead s size d x n extra k
  | .diagonal => diagonalRead s size d x n k

theorem valid (r k : Nat) (mode : Mode) :
    report s p.size D X n r k mode ↔ CTS.halted (iterateSource CTS.next C n) := by
  cases mode
  · exact local_exact _ _ _ _ _ _ _ (Nat.min_le_left ..)
  · exact far_exact ..
  · exact diagonal_exact ..

theorem intermittent (r k : Nat → Nat) (mode : Nat → Mode)
    (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ report s p.size D X m (r m) (k m) (mode m)) ↔
      Halts CTS.next CTS.halted C := by
  simp only [valid]
  simpa only [Reader.exact_answer] using Reader.arbitrary_omissions s p w service live cut

theorem universal {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
    (r k : Nat → Nat) (mode : Nat → Mode)
    (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ report s 8 (Queue.data Fixed.source).length
      (Fixed.encoding.row (Fixed.input prog z)) i (r i) (k i) (mode i)) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (intermittent s Fixed.source (Fixed.input prog z) r k mode service live cut).trans
    (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West

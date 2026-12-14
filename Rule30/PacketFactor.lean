import Rule30.PacketGuard

/-!
A finite control with four programmable transitions. A read of
one stored bit chooses between two literal command bits. Every
iteration moves the active cut and preserves the entire unread tape.
-/
namespace Rule30.Diagonal.Packets
open Sections (drop Same)
open Forward (act compile Program)

def shift (w : Stream) (k : Nat) : Stream := fun i => w (i+k)

def track (w : Stream) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => act (w k) (track w s k)

theorem compiled (p : Program) (s : Bool) (k : Nat) :
    track (compile p) s k = Forward.eval p s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [track,ih,compile,Forward.table,Forward.eval]

def cut (k : Nat) := 2+228*k

variable {u v : Tape} {n : Nat} {x : Bool} {w : Stream}

theorem Frame.forever (h : Frame u n x w) (k : Nat) :
    Frame (powers u (84*k)) (n+228*k) (track w x k) (shift w k) := by
  induction k with
  | zero => simpa [powers,shift,track]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Sweep.powers_add,← Nat.add_assoc,track]
    have a := ih.next
    rw [show shift w k 0 = w k by simp [shift],
      show (fun i => shift w k (i+1)) = shift w (k+1) by
        funext i;unfold shift;rw [show i+1+k=i+(k+1) by omega]] at a
    exact a

theorem factor (x : Bool) (w : Stream) (k : Nat) :
    Frame (powers (input x w) (84*k)) (cut k) (track w x k) (shift w k) :=
  (start x w).forever k

theorem program (x : Bool) (p : Program) (k : Nat) :
    drop (powers (input x (compile p)) (84*k)) (cut k) =
      marked (Forward.eval p x k) (shift (compile p) k) := by
  rw [← compiled]
  exact (factor x (compile p) k).data

theorem Frame.here (h : Frame u n x w) : u n = (true,x) := congrFun h.data 0

theorem Frame.fields (h : Frame u n x w) :
    (u (n+125)).2 = act (w 0) false ∧ (u (n+70)).1 = act (w 0) true := by
  have a := raw w x 0
  rw [← h.data] at a
  exact a

/-- The next marker contains exactly one of the two raw input bits,
selected by the current marker. -/
def selected (u : Tape) (n : Nat) :=
  if (u n).2 then (u (n+70)).1 else (u (n+125)).2

theorem Frame.select (h : Frame u n x w) :
    selected u n = act (w 0) x := by
  rw [selected,h.here,h.fields.1,h.fields.2]
  cases x <;> rfl

theorem Frame.turns (h : Frame u n x w) :
    powers u 84 (n+228) = (true,selected u n) := by
  rw [h.select,h.next.here]

/-- At each checkpoint the command just read has the same fields
as in the original input. -/
theorem unchanged (x : Bool) (w : Stream) (k i : Nat) (hi : 0 < i) :
    powers (input x w) (84*k) (cut k+i) = input x w (cut k+i) := by
  have a := congrFun (factor x w k).data i
  have b := congrFun (start x w).data (228*k+i)
  rw [Sections.drop,marked,if_neg (by omega),stream,shift] at a
  rw [Sections.drop,marked,if_neg (by omega),stream,
      show (228*k+i)/228=i/228+k by omega,show (228*k+i)%228=i%228 by omega] at b
  rw [a,cut,Nat.add_assoc,b]

/-- Replace the register and arbitrary unread suffix, leaving
the whole processed prefix untouched. -/
def splice (u : Tape) (n : Nat) (z : Bool) (v : Stream) : Tape := fun i =>
  if i<n then u i else marked z v (i-n)

theorem Active.splice {u : Tape} {n : Nat} (a : Active u n) (z : Bool) (v : Stream) :
    Frame (Packets.splice u n z v) n z v := by
  constructor
  · exact a.prefix (fun _ hi => (if_pos hi).symm)
  funext i
  rw [Sections.drop,Packets.splice,if_neg (by omega),Nat.add_sub_cancel_left]

def edit (u : Tape) (n : Nat) (z : Bool) : Tape := fun i =>
  if i=n then (true,z) else u i

/-- Even a bare one-bit edit works. No other digit needs repair. -/
theorem Frame.edit (h : Frame u n x w) (z : Bool) :
    Frame (Packets.edit u n z) n z w := by
  constructor
  · exact h.active.prefix (fun _ hi => (if_neg (Nat.ne_of_lt hi)).symm)
  funext i
  cases i with
  | zero => simp [drop,Packets.edit,marked]
  | succ i =>
    rw [drop,Packets.edit,if_neg (by omega)]
    exact congrFun h.data (i+1)

end Rule30.Diagonal.Packets

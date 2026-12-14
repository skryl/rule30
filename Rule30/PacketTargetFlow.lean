import Rule30.PacketWrite

/-!
Physical transfer to the next program stage and all future commands.
The old target just before the write and the new target just after
it can each be changed as a single physical site.
-/
namespace Rule30.Diagonal.Packets
open Sections

abbrev Scans := Nat → Tape

structure Continues (v : Scans) (s m : Nat) (z : Bool) (xs : Records) (w : Stream) : Prop where
  input : Point (v s) m z xs w
  future : ∀ k, v (s+k) = powers (v s) k

variable {v : Scans} {r : Row} {s m n : Nat} {d x b a : Bool} {xs : Records} {w : Stream}

theorem Point.here {u : Tape} (h : Point u n x xs w) : u n = (true,x) := by
  cases xs with
  | nil => exact h.exit.here
  | cons c xs =>
    rcases c with ⟨c,z⟩
    exact h.stage.sites.1

theorem Continues.read (h : Continues v s m x xs w) : v s m = (true,x) := h.input.here

theorem Continues.follow (ys : Records) (h : Continues v s m x (ys++xs) w) :
    Point (v (s+89*ys.length)) (m+241*ys.length) (fold ys x) xs w := by
  rw [h.future]
  exact Point.follow _ h.input

theorem Continues.forever (h : Continues v s m x xs w) (k : Nat) :
    Frame (v (s+89*xs.length+84*k)) (m+241*xs.length+228*k)
      (track w (fold xs x) k) (shift w k) := by
  have a : Point (v s) m x (xs++[]) w := by rw [List.append_nil];exact h.input
  rw [Nat.add_assoc,h.future,Sweep.powers_add]
  exact (Point.follow xs a).exit.forever _

theorem continue_after {q : Digit}
    (h : Linked (v s) m q (feed (queue w xs)))
    (e : ∀ k, v (s+k) = powers (v s) k) :
    Continues v (s+5) (m+13) q.2 xs w := by
  have g := h.transfer
  rw [route_action] at g
  constructor
  · rw [e];exact ⟨g.1,g.2⟩
  · intro k
    rw [Nat.add_assoc,e,e,Sweep.powers_add]

theorem overwrite (z : Bool) (h : pairAt r s m = (a,d)) :
    Sweep.plant r s m (a,z) = Forward.put (run r (s+m)) (↑s-↑m) z := by
  rw [Sweep.physical,Prod.mk.injEq] at h
  have e := h.1
  rw [show (↑(s+m):Int)-2*(m:Int)-1=↑s-↑m-1 by omega] at e
  funext i
  rw [Sweep.plant,Forward.put]
  split
  · rename_i hi
    rw [if_neg (by omega),hi,e]
  rfl

theorem Stage.pre {t : Tape} (g : Blank r)
    (h : Stage (pairAt r s) n x b d t) :
    Pending (pairAt r (s+83)) (n+228) (!(x && b)) d (feed t) := by
  rw [Sweep.orbit g]
  exact h.pending

theorem Stage.post {t : Tape} (g : Blank r)
    (h : Stage (pairAt r s) n x b d t) :
    Linked (pairAt r (s+84)) (n+228) (raised x b d) (feed t) := by
  rw [Sweep.orbit g]
  exact h.write

theorem Stage.send (g : Blank r) (h : Stage (pairAt r s) n x b d (queue w xs)) :
    Continues (pairAt r) (s+89) (n+241) (result x b d) xs w := by
  constructor
  · rw [Sweep.orbit g]
    exact ⟨h.exit.1,h.exit.2⟩
  exact Sweep.orbit g _

theorem Stage.before (g : Blank r) (h : Stage (pairAt r s) n x b d (queue w xs)) (z : Bool) :
    let m := n+228
    let a := s+83
    let t := Sweep.branch r a m (true,z)
    Sweep.plant r a m (true,z) = Forward.put (run r (a+m)) (↑a-↑m) z ∧
    t (s+84) m = raised x b z ∧
    Continues t (s+89) (n+241) (result x b z) xs w := by
  dsimp only
  have p := Stage.pre g h
  let t := Sweep.branch r (s+83) (n+228) (true,z)
  have e : t (s+83) = edit (pairAt r (s+83)) (n+228) z := single_edit g p.ready z
  have f (k : Nat) : t (s+83+k) = powers (t (s+83)) k := Sweep.continuous g _ _ _ _
  have a : Linked (t (s+84)) (n+228) (raised x b z) (feed (queue w xs)) := by
    rw [show s+84=s+83+1 by omega,f,e]
    exact (p.edit z).write
  have later (k : Nat) : t (s+84+k) = powers (t (s+84)) k := by
    rw [show s+84=s+83+1 by omega,Nat.add_assoc,f,f,Sweep.powers_add]
  have c := continue_after a later
  rw [raised_bit] at c
  exact ⟨overwrite z p.ready,a.here,c⟩

theorem Stage.after (g : Blank r) (h : Stage (pairAt r s) n x b d (queue w xs)) (z : Bool) :
    let m := n+228
    let a := s+84
    let q := ((raised x b d).1,z)
    Sweep.plant r a m q = Forward.put (run r (a+m)) (↑a-↑m) z ∧
    Continues (Sweep.branch r a m q) (s+89) (n+241) z xs w := by
  dsimp only
  have p := Stage.post g h
  exact ⟨overwrite z p.here,continue_after
    (Linked.patch g p ((raised x b d).1,z)) (Sweep.continuous g _ _ _)⟩

end Rule30.Diagonal.Packets

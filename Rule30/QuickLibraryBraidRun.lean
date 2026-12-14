import Rule30.QuickLibraryBraidStrip

/-!
Closed recurrence. The address of the next record is the datum
selected from the current record. No later address is supplied to
the encoder. All unread records recover their two literal data bits
simultaneously at tick 12 + 192 k.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet

def time (k : Nat) := 11+192*k

def reader (j : Int) (k : Nat) := j+11-82*↑k

def control (a : Bool) (s : Tape) : Nat → Bool
  | 0 => a
  | k+1 => select (control a s k) (s k)

structure Loaded (x : Row) (j : Int) (a : Bool) (s : Tape) (n : Nat) : Prop where
  header : Has x j 32 (launch a)
  strip : Strip x j s 0 n

structure Live (x : Row) (j : Int) (a : Bool) (s : Tape) (n : Nat) : Prop where
  address : Has x j 10 (tag a)
  strip : Strip x j s 11 n

variable {x : Row} {j : Int} {a : Bool} {s : Tape} {n m k : Nat}

theorem Loaded.take (h : Loaded x j a s n) (le : m≤n) : Loaded x j a s m :=
  ⟨h.header,h.strip.take le⟩

theorem Loaded.opening (h : Loaded x j a s n) :
    Live (run x 11) (j+11) a s n ∧ Guard x (foot j n) 0 11 := by
  have u := begin h.header
  have g : Guard x j 0 11 := by
    intro t ht
    rw [Nat.zero_add]
    exact u.2 t ht
  exact ⟨⟨u.1,h.strip.after g⟩,h.strip.guard g⟩

theorem Live.next (h : Live x j a s n) (pos : 0<n) :
    Live (run x 192) (j-82) (select a (s 0)) (skip s 1) (n-1) ∧
      Guard x (foot j n) 11 192 := by
  have u := crossing (h.strip.head pos) h.address
  have g : Guard x (j-274) 11 192 := u.2
  have v := h.strip.tail.after g
  rw [show j-274+↑(192:Nat)=j-82 by omega] at v
  rw [show foot j n=foot (j-274) (n-1) by unfold foot;omega]
  exact ⟨⟨u.1,v.phase (by decide)⟩,h.strip.tail.guard g⟩

theorem Loaded.scan (h : Loaded x j a s n) (le : k≤n) :
    Live (run x (time k)) (reader j k) (control a s k) (skip s k) (n-k) ∧
      Guard x (foot j n) 0 (time k) := by
  induction k with
  | zero =>
    rw [show reader j 0=j+11 by unfold reader;omega,
      show skip s 0=s by funext i;rw [skip,Nat.zero_add]]
    exact h.opening
  | succ k ih =>
    obtain ⟨live,guard⟩ := ih (by omega)
    obtain ⟨next,edge⟩ := live.next (by omega)
    rw [show foot (reader j k) (n-k)=foot j n+↑(time k) by
      unfold reader foot time;omega] at edge
    rw [show time (k+1)=time k+192 by unfold time;omega,run_add,
      show reader j (k+1)=reader j k-82 by unfold reader;omega,
      show skip s (k+1)=skip (skip s k) 1 by funext i;unfold skip;rw [Nat.add_assoc],
      show n-(k+1)=n-k-1 by omega]
    exact ⟨next,guard.concat (edge.phase (by unfold time;omega))⟩

theorem Loaded.address (h : Loaded x j a s n) (le : k≤n) :
    run x (time k+1) (reader j k+1+7)=control a s k :=
  display (h.scan le).1.address

theorem Live.data (h : Live x j a s n) (lt : k<n) :
    step x (foot (j+1) k-79)=(s k).1 ∧ step x (foot (j+1) k-11)=(s k).2 := by
  have u := h.strip k lt
  rw [show foot j (k+1)=foot j k-274 by unfold foot;omega] at u
  rw [show foot (j+1) k=foot j k+1 by unfold foot;omega]
  exact raw u

theorem Loaded.data (h : Loaded x j a s n) (le : k≤m) (lt : m<n) :
    let y := run x (time k+1)
    let p := foot (reader j k+1) (m-k)
    y (p-79)=(s m).1 ∧ y (p-11)=(s m).2 := by
  have u := (h.scan (k:=k) (by omega)).1.data (k:=m-k) (by omega)
  rw [show skip s k (m-k)=s m by rw [skip,show k+(m-k)=m by omega]] at u
  exact u

/-- The recurrence expressed entirely at physical sites. -/
theorem Loaded.feedback (h : Loaded x j a s n) (lt : k<n) :
    let y := run x (12+192*k)
    let p := j+12-82*↑k
    run x (204+192*k) (p-82+7)=if y (p+7) then y (p-11) else y (p-79) := by
  have u := h.data (Nat.le_refl k) lt
  simp only [Nat.sub_self,foot,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at u
  simp only
  rw [show 12+192*k=time k+1 by unfold time;omega,
      show 204+192*k=time (k+1)+1 by unfold time;omega,
      show j+12-82*↑k=reader j k+1 by unfold reader;omega,
      show reader j k+1-82=reader j (k+1)+1 by unfold reader;omega,
      h.address (by omega),h.address (by omega),u.1,u.2]
  rfl

end Rule30.Quick.Seven.Library.Braid

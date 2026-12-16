import Rule30.DrumPitchSocketSlot

/-! A common western exterior and exactly two independent input cells. Every site from +5 eastward is unconstrained. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (code Tape)

def slot (p : Policy) (n j : Nat) := script (active (mode p j)) (select p j) n
def tape (p : Policy) (n j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => slot p n j++tape p n (j+1) m

def west (p : Policy) (n j : Nat) : Row := fun i => code (tape p n j (-i).toNat) i

def base (p : Policy) (n : Nat) : Row := fun i =>
  if i<0 then west p n 0 i else (entry 0).testBit i.toNat

def raw (p : Policy) (n : Nat) (tail : Row) : Row := fun i =>
  if i<5 then film (base p n) i else tail i

def row (p : Policy) (n : Nat) (u : Data) (tail : Row) := patch (raw p n tail) u

def Stored (p : Policy) (n j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (tape p n j m) 20 (entry (turn (lane p j) u))

def Fresh (p : Policy) (n j : Nat) (x : Row) (u : Data) :=
  ∀m,Loaded x (tape p n (j+1) m) (active (mode p j)) (select p j) n (turn (lane p j) u)

theorem enough (p : Policy) (n j m : Nat) : m≤(tape p n j m).length := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tape,List.length_append,slot,total,blocks]
    have := ih (j+1)
    omega

theorem splitTape (p : Policy) (n j m k : Nat) :
    tape p n j (m+k)=tape p n j m++tape p n (j+m) k := by
  induction m generalizing j with
  | zero => simp [tape]
  | succ m ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem supply (p : Policy) (n j m : Nat) : Tape (west p n j) (tape p n j m) := by
  intro i lo hi
  let k := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (tape p n j m) (tape p n (j+m) k) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (tape p n j k) (tape p n (j+k) m) i
    (by have z := enough p n j k;unfold k at *;omega) hi
  rw [← splitTape] at a d
  rw [Nat.add_comm k m] at d
  exact d.symm.trans a

theorem prepared (p : Policy) (n : Nat) : Stored p n 0 (base p n) 0 := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply p n 0 m i lo hi
  intro i l
  rw [base,if_neg (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  rfl

theorem Stored.enter {p : Policy} {n j : Nat} {x : Row} {u : Data} (h : Stored p n j x u) :
    Fresh p n j (film x) u ∧ (active (mode p j)=true → film x 4=status (turn (lane p j) u)) := by
  have a (m : Nat) := h (m+1)
  simp only [tape,slot] at a
  exact ⟨fun m => (Socket.enter (a m)).1,(Socket.enter (a 0)).2⟩

theorem Stored.left {p : Policy} {n j : Nat} {x : Row} {u : Data} (h : Stored p n j x u)
    (i : Int) (hi : i<0) : x i=west p n j i :=
  (h (-i).toNat).tape i (by have z := enough p n j (-i).toNat;omega) hi

theorem boot (p : Policy) (n : Nat) (u : Data) (tail : Row) : Fresh p n 0 (row p n u tail) u := by
  intro m
  obtain ⟨a,b⟩ := (prepared p n).enter
  have z := (a m).open rfl
  have w : ∀i,i<5 → raw p n tail i=film (base p n) i := by
    intro i l;rw [raw,if_pos l]
  exact (z.free (b rfl) w).write u

theorem exterior (p : Policy) (n : Nat) (u : Data) (tail : Row) (i : Int) (l : 5≤i) :
    row p n u tail i=tail i := by
  rw [row,patch,EdgeTrain.put,if_neg (by omega),EdgeTrain.put,if_neg (by omega),raw,if_neg (by omega)]

theorem changedSites (p : Policy) (n : Nat) (u v : Data) (tail : Row) (i : Int) :
    row p n u tail i≠row p n v tail i ↔
      (i= -1 ∧ front u≠front v) ∨ (i=2 ∧ rear u≠rear v) := by
  by_cases a : i= -1
  · subst i;simp [row,patch,EdgeTrain.put]
  by_cases b : i=2
  · subst i;simp [row,patch,EdgeTrain.put]
  simp [row,patch,EdgeTrain.put,a,b]

theorem initialLight (p : Policy) (n : Nat) (u : Data) (tail : Row) :
    row p n u tail 4=true := by
  rw [row,patch,EdgeTrain.put,if_neg (by decide),EdgeTrain.put,if_neg (by decide),raw,if_pos (by decide)]
  exact (prepared p n).enter.2 rfl

end Rule30.DrumPitch.Carry.Duplex.Socket

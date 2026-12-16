import Rule30.WatchHeadCanalMeterThirteenSplit

/-! Site +8 starts as the b input. The generated occupancy
for the first conditional write returns to +8 at tick 4.
Both slot indicators are then independently assignable. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Packet Plan.Packed
open Two (Data)
open Compass.Pulse (Word)
open Cycle (slot)

def seed (p : Data) := 0x8036+2048*(!p.1).toNat+128*p.2.toNat
def Start (x : Row) (p : Data) := Lower x 0 11 ∧ Has x 1 16 (seed p)
def source (p : Data) := lay 0 11 (seed p)
def loaded (x : Row) : Data := (!x 12,x 8)
def written (x : Row) : Data := (!x 8,!x 6)
def assign (x : Row) (q : Data) := trial (trial x 8 (!q.1)) 6 (!q.2)
def update (x : Row) (q : Data) (t : Nat) :=
  if t=3 then assign (Rule30.step x) q else Rule30.step x
def history (x : Row) (q : Data) : Nat → Row
  | 0 => x
  | t+1 => update (history x q t) q t

def choose (p q : Data) (t : Nat) := if t<4 then p else q
def edge (p : Data) := if !p.1 && p.2 then 13 else 21
def image (t z : Nat) (v : Bool) :=
  evolve (join 1 1 (beat 3 t).toNat (join 1 19 z v.toNat)) 1 % 2^19
def wire (z : Nat) (q : Data) :=
  (z &&& 0x7faff) ||| (1024*(!q.1).toNat+256*(!q.2).toNat)
def move (t z : Nat) (v : Bool) (q : Data) :=
  if t=3 then wire (image t z v) q else image t z v

/-- Slot references are physical sites +1 through +12. -/
def display (f : Fin 13 → Bool) : Nat → Word
  | 0 => [!f 12,f 2,f 8,f 1]
  | 1 => [f 1,f 8,f 3] ++ slot (!f 11) (f 4)
  | 2 => [f 6,f 1] ++ slot (!f 11) (f 2) ++ [f 3]
  | 3 => [f 1] ++ slot (!f 12) (f 4) ++ [f 2] ++
      slot (!f 7) (f 5) ++ slot (!f 7) (f 3)
  | 4 => slot (!f 8) (f 1) ++ [f 2] ++ slot (!f 6) (f 3) ++ slot (!f 6) (f 4)
  | 5 => slot (f 5) (f 9) ++ slot (f 5) (!f 9) ++ [f 2]
  | 6 => slot (!f 1) (f 4) ++ slot (!f 1) (f 2) ++ slot (f 8) (f 1) ++ slot (f 8) (f 7)
  | 7 => slot (f 2) (f 1) ++ slot (!f 8) (f 3) ++ slot (!f 8) (f 2)
  | 8 => slot (f 1) (!f 3) ++ [f 7] ++ slot (!f 7) (f 3) ++ slot (!f 7) (f 3)
  | 9 => [!f 6] ++ slot (f 4) (f 2)
  | 10 => slot (!f 1) (!f 2) ++ slot (f 7) (f 3)
  | _ => []

def readAt (y : Nat → Row) (k : Nat) : Word :=
  if k<11 then display (fun i => y (time k) ↑i.val) k else Cycle.readAt y k
def Aligned (y : Nat → Row) (p : Data) :=
  ∀k,Covers p k → readAt y k=(current p k).tape

theorem mounted (p : Data) : Start (source p) p :=
  ⟨lower _ _ _,fun i _ => (upper 0 11 (seed p) i).symm⟩

theorem future (x : Row) (q : Data) {t : Nat} (l : 4≤t) (i : Nat) :
    history x q (t+i)=run (history x q t) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show t+(i+1)=t+i+1 by omega,history,update,if_neg (by omega),ih];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split

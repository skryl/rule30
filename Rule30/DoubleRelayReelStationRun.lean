import Rule30.DoubleRelayReelStation

/-!
All three digits now return to fixed sites. A common western supply
is determined by the incoming stream alone. The stream may be
arbitrary and the eastern continuation is unrestricted.
-/
namespace Rule30.DoubleRelay.Reel.Station
open Routing.Op (LeftEq Pins)
open Diagonal.Packets.Spatial
open Nand (Pair)
open Feed (packet update trace Stream Digit)
set_option Elab.async false

def build (f : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => plate (f i) (build f (i+1) k)

def tape (f : Stream) (i : Nat) : Row := fun j =>
  build f i ((-j).toNat/period+1) j

def seed (f : Stream) (p : Pair) (c : Bool) (r : Row) : Row := fun j =>
  if j<0 then tape f 0 j else if j<8 then (Feed.row p c).testBit j.toNat else r j

structure Live (x : Row) (f : Stream) (i : Nat) (p : Pair) (c : Bool) : Prop where
  west : LeftEq x (tape f i)
  data : packet x p c

variable {x : Row} {p : Pair} {c : Bool} {f : Stream} {i k : Nat}

private theorem close (f : Stream) (i : Nat) {m n : Nat} (le : m≤n) :
    Pins (build f i m) (period*m) (build f i n) := by
  induction m generalizing i n with
  | zero => intro j l h;omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ,Nat.add_comm (period*m)]
      exact plateSame (f i) (ih (i+1) (by omega : m≤n))

theorem compiled (f : Stream) (i n : Nat) :
    Pins (build f i n) (period*n) (tape f i) := by
  intro j lo hi
  rcases Nat.le_total n ((-j).toNat/period+1) with h|h
  · exact close f i h j lo hi
  · have z : (-j).toNat<period*((-j).toNat/period+1) := by unfold period;omega
    exact (close f i h j (by omega) hi).symm

theorem supply (f : Stream) (i : Nat) :
    LeftEq (tape f i) (plate (f i) (tape f (i+1))) := by
  intro j hi
  let k := (-j).toNat/period
  have b : (-j).toNat<period*(k+1) := by dsimp [k,period];omega
  have e := compiled f i (k+1) j (by omega) hi
  rw [Nat.mul_succ] at b
  exact e.symm.trans (plateSame (f i) (compiled f (i+1) k) j (by omega) hi)

theorem start (f : Stream) (p : Pair) (c : Bool) (r : Row) :
    Live (seed f p c r) f 0 p c := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem Live.ready (h : Live x f i p c) :
    Prepared x (tape f (i+1)) p c (f i) :=
  ⟨h.west.trans (supply f i),h.data⟩

theorem Live.next (h : Live x f i p c) : Live (run x period) f (i+1) (update p c) (f i) :=
  ⟨h.ready.returns.1,h.ready.returns.2⟩

theorem Live.again (h : Live x f i p c) (k : Nat) :
    Live (run x (period*k)) f (i+k) (trace f i p c k).1 (trace f i p c k).2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,trace,Nat.add_succ]
    exact ih.next

theorem Live.report (h : Live x f i p c) (k : Nat) :
    ((run x (period*k) 3,run x (period*k) 7),run x (period*k) 4)=trace f i p c k :=
  Prod.ext (h.again k).data.read.1 (h.again k).data.read.2

theorem Live.feedback (h : Live x f i p c) (k : Nat) :
    let z := run x (period*k)
    let u := run x (period*(k+1))
    u 3=(if z 4 then !(z 3 && z 7) else z 3) ∧
    u 7=(z 3 == z 4) ∧ u 4=f (i+k) ∧ run x (period*k+12) 1=(!u 3) := by
  have g := h.again k
  have a := g.next.data.read
  have d := g.data.read
  have e := g.ready.contact
  dsimp only
  rw [Nat.mul_succ,run_add,run_add x (period*k) 12]
  have s : run x (period*k) 3=(trace f i p c k).1.1 := congrArg Prod.fst d.1
  have t : run x (period*k) 7=(trace f i p c k).1.2 := congrArg Prod.snd d.1
  have w := congrArg Prod.fst a.1
  have v := congrArg Prod.snd a.1
  dsimp only [Nand.read] at w v
  rw [s,t,d.2,a.2,w,v,e,Feed.truth]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Live.edit (h : Live x f i p c) (j : Digit) :
    Live (j.edit x) f i (j.changed p c).1 (j.changed p c).2 := by
  constructor
  · intro l hl
    have g : 0≤j.site := by cases j <;> decide
    rw [Digit.edit,Recurrent.toggle,if_neg (by omega)]
    exact h.west _ hl
  · have a := Recurrent.changed h.data j.site.toNat
    rw [j.bits,show 0+(j.site.toNat:Int)=j.site by cases j <;> decide] at a
    exact a

theorem Live.replay (h : Live x f i p c) (k : Nat) (j : Digit) (n : Nat) :
    let z := run x (period*k)
    let r := j.changed (Nand.read z) (z 4)
    let w := run (j.edit z) (period*n)
    (Nand.read w,w 4)=trace f (i+k) r.1 r.2 n := by
  have a := h.again k
  have e := ((a.edit j).again n).data.read
  dsimp only
  rw [a.data.read.1,a.data.read.2]
  exact Prod.ext e.1 e.2

theorem Live.periodic (h : Live x f i p c) (r : Nat) (pos : 0<r)
    (cycle : ∀ j, f (j+r)=f j) : Repeats x (-1-period*(r:Int)) (2^(2*(period*r))) := by
  have e : ∀ (a n : Nat), build f (a+r) n=build f a n := by
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [build,build,cycle,show a+r+1=a+1+r by omega,ih]
  have l : tape f (i+r)=tape f i := by
    funext j
    unfold tape
    rw [e]
  have z := (h.again r).west
  rw [l] at z
  apply Determined.repeats
  apply determines (s:=0) (d:=period*r) (by unfold period;omega) (by omega)
  intro j hj
  have a := (z.trans h.west.symm) (j+↑(period*r)) (by unfold period at *;omega)
  simpa [Diagonal.Packets.Ground.right,run] using a

end Rule30.DoubleRelay.Reel.Station

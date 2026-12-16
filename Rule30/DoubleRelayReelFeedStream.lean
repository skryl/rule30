import Rule30.DoubleRelayReelFeedPin

/-!
One compiled program for an arbitrary stream of third inputs. It is
independent of all three digits of the initial packet. All successor
readings are on the original orbit. A periodic stream admits a common
eventually periodic western background.
-/
namespace Rule30.DoubleRelay.Reel.Feed
open Packet Routing Routing.Op Diagonal.Packets.Spatial
open Nand (Pair frame)
set_option Elab.async false

abbrev Stream := Nat → Bool

def build (f : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => pre (f i) (build f (i+1) k)

def tape (f : Stream) (i : Nat) : Row := fun j =>
  build f i ((-j).toNat/38+1) j

def seed (f : Stream) (p : Pair) (c : Bool) (r : Row) : Row := fun j =>
  if j<0 then tape f 0 j else if j<8 then (row p c).testBit j.toNat else r j

def trace (f : Stream) (i : Nat) (p : Pair) (c : Bool) : Nat → Pair × Bool
  | 0 => (p,c)
  | k+1 => let u := trace f i p c k
           (update u.1 u.2, f (i+k))

structure Live (x : Row) (f : Stream) (i : Nat) (p : Pair) (c : Bool) : Prop where
  west : LeftEq x (tape f i)
  data : packet x p c

variable {x : Row} {p : Pair} {c : Bool} {f : Stream} {i k : Nat}

private theorem close (f : Stream) (i : Nat) {m n : Nat} (le : m≤n) :
    Pins (build f i m) (38*m) (build f i n) := by
  induction m generalizing i n with
  | zero => intro j l h;omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ,Nat.add_comm (38*m)]
      exact keep (f i) (ih (i+1) (by omega : m≤n))

theorem compiled (f : Stream) (i n : Nat) :
    Pins (build f i n) (38*n) (tape f i) := by
  intro j lo hi
  rcases Nat.le_total n ((-j).toNat/38+1) with h|h
  · exact close f i h j lo hi
  · have z : (-j).toNat<38*((-j).toNat/38+1) := by omega
    exact (close f i h j (by omega) hi).symm

theorem supply (f : Stream) (i : Nat) :
    LeftEq (tape f i) (pre (f i) (tape f (i+1))) := by
  intro j hi
  let k := (-j).toNat/38
  have b : (-j).toNat<38*(k+1) := by dsimp [k];omega
  have e := compiled f i (k+1) j (by omega) hi
  rw [Nat.mul_succ] at b
  exact e.symm.trans (keep (f i) (compiled f (i+1) k) j (by omega) hi)

theorem start (f : Stream) (p : Pair) (c : Bool) (r : Row) :
    Live (seed f p c r) f 0 p c := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem Live.prepared (h : Live x f i p c) :
    LeftEq x (pre (f i) (tape f (i+1))) := h.west.trans (supply f i)

theorem Live.next (h : Live x f i p c) :
    Live (frame x 1) f (i+1) (update p c) (f i) :=
  ⟨(returned h.prepared h.data).1,(returned h.prepared h.data).2⟩

theorem Live.again (h : Live x f i p c) (k : Nat) :
    Live (frame x k) f (i+k) (trace f i p c k).1 (trace f i p c k).2 := by
  induction k with
  | zero => rwa [frame,visit_zero,trace,Nat.add_zero]
  | succ k ih =>
    rw [frame,visit_add,trace,Nat.add_succ]
    exact ih.next

theorem Live.port (h : Live x f i p c) : x (-34)=(!f i) := literal h.prepared h.data

theorem Live.report (h : Live x f i p c) (k : Nat) :
    ((run x (26*k) (3-12*(k:Int)),run x (26*k) (7-12*(k:Int))),
      run x (26*k) (4-12*(k:Int)))=trace f i p c k ∧
    run x (26*k) (-34-12*(k:Int))=(!f (i+k)) := by
  have a := h.again k
  exact ⟨Prod.ext a.data.read.1 a.data.read.2,a.port⟩

theorem Live.feedback (h : Live x f i p c) (k : Nat) :
    let z := frame x k
    let u := frame x (k+1)
    u 3=(if z 4 then !(z 3 && z 7) else z 3) ∧
    u 7=(z 3 == z 4) ∧ u 4=(!z (-34)) ∧ run z 12 1=(!u 3) := by
  have g := h.again k
  have a := g.next.data.read
  have d := g.data.read
  have e := contact (y:=(restore (f (i+k))).load (tape f (i+k+1))) g.prepared g.data
  have o : frame x (k+1)=frame (frame x k) 1 := visit_add _ _ _ _ _
  dsimp only
  rw [o]
  have s : frame x k 3=(trace f i p c k).1.1 := congrArg Prod.fst d.1
  have t : frame x k 7=(trace f i p c k).1.2 := congrArg Prod.snd d.1
  rw [s,t,d.2,g.port,Bool.not_not,a.2,
    show frame (frame x k) 1 3=_ from congrArg Prod.fst a.1,
    show frame (frame x k) 1 7=_ from congrArg Prod.snd a.1,e,truth]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Live.admission (h : Live x f i p c) (k : Nat) :
    let z := frame x k
    Nand.read (frame (Feed.port z) 1)=Nand.read (frame x (k+1)) ∧
    frame (Feed.port z) 1 4≠frame x (k+1) 4 := by
  have g := h.again k
  have d := (isolated g.prepared g.data).read
  have r := g.next.data.read
  dsimp only
  rw [show frame x (k+1)=frame (frame x k) 1 from visit_add _ _ _ _ _,
    d.1,d.2,r.1,r.2]
  simp

theorem Live.periodic (h : Live x f i p c) (r : Nat) (pos : 0<r)
    (period : ∀ j, f (j+r)=f j) : Repeats x (-1-38*(r:Int)) (2^(2*(26*r))) := by
  have e : ∀ (a n : Nat), build f (a+r) n=build f a n := by
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [build,build,period,show a+r+1=a+1+r by omega,ih]
  have l : tape f (i+r)=tape f i := by
    funext j
    unfold tape
    rw [e]
  have z := (h.again r).west
  rw [l] at z
  apply Determined.repeats
  apply determines (s:=0) (d:=38*r) (by omega) (by omega)
  intro j hj
  have a := (z.trans h.west.symm) (j+38*r) (by omega)
  dsimp only [frame,visit] at a
  rw [show j+38*(r:Int)-↑(12:Nat)*r=j+↑(26*r) by omega] at a
  simpa [Diagonal.Packets.Ground.right,run] using a

end Rule30.DoubleRelay.Reel.Feed

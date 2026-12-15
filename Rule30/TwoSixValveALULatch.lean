import Rule30.TwoSixValveALU

/-!
At the final emission the controller stores two earlier physical
samples, its position and elapsed time. The low bit comes directly
from the reply board. The two possible low bits lead to two ordinary
Rule 30 futures displaying a digit and its opposite-parity partner.
-/
namespace Rule30.Two.Six.Valve.ALU
open Ray.Field (Board Calibrated)
open Log (Holds address cell target)

structure Latch where
  offset : Nat
  index : Nat
  elapsed : Nat
  mi : Bool
  hi : Bool

def hold (s : Board) (o : Nat) (q : Lines) : Latch :=
  ⟨o,Log.limit s o,q.lo.time s,q.mi.sample s,q.hi.sample s⟩

def give (s : Board) (q : Lines) := s.after (q.lo.time s)

def Latch.digit (c : Latch) (s : Board) := Log.triple (s.row (-2)) c.mi c.hi
def Latch.start (c : Latch) := address c.offset c.index
def Latch.push (c : Latch) (s : Board) :=
  continueAt s c.start c.elapsed (target (c.digit s)) 6

def Latch.duration (c : Latch) (s : Board) :=
  let j := 2^c.start-c.elapsed
  j+2^c.start*rounds (s.after j) c.start (target (c.digit s)) 6

def put (s : Board) (o : Nat) (mode : Mode) (a b c : Nat) :=
  let q := route mode a b c
  (hold s o q).push (give s q)

theorem Latch.follows (c : Latch) (s : Board) : c.push s=s.after (c.duration s) := by
  rw [push,continueAt,paint,Log.after_add]
  rfl

theorem Latch.changed (c : Latch) (s : Board) :
    c.digit (flip s)=c.digit s ^^^ 1 := by
  rw [digit,digit,flip,imposed]
  exact (show ∀ a b d : Bool,
    Log.triple (!a) b d=Log.triple a b d ^^^ 1 by decide) _ _ _

theorem Latch.three (c : Latch) (s : Board) : c.digit s<8 :=
  (show ∀ a b d : Bool, Log.triple a b d<8 by decide) _ _ _

structure Visible (c : Latch) (s : Board) (d : Nat) : Prop where
  legal : d<6
  forward : 0<c.duration s
  stored : cell (s.after (c.duration s)) c.offset c.index=d
  endAt : cell (s.after (c.duration s)) c.offset (c.index+1)=7

variable {s : Board}

theorem Latch.visible (c : Latch) (h : Calibrated s) (l : c.elapsed<2^c.start)
    (g : c.digit s<6) : Visible c s (c.digit s) := by
  have a : ∀ j<6, (c.push s).read (c.start+j)=target (c.digit s) j :=
    (matched (h.after _) _ _ _).2
  rw [c.follows] at a
  let u := s.after (c.duration s)
  refine ⟨g,by simp only [duration];omega,?_,?_⟩
  · change Log.triple (u.read (c.start+0)) (u.read (c.start+1)) (u.read (c.start+2))=_
    unfold u
    rw [a _ (by decide),a _ (by decide),a _ (by decide)]
    exact Log.decode _ (c.three s)
  rw [cell,show address c.offset (c.index+1)=c.start+3 by unfold start address;omega]
  change Log.triple (u.read (c.start+3)) (u.read (c.start+4)) (u.read (c.start+5))=_
  unfold u
  rw [a _ (by decide),a _ (by decide),a _ (by decide)]
  rfl

variable {o a b c : Nat} {w : List Nat}

theorem room (h : Holds s o w) (l : 10≤address o w.length)
    {q : Lines} (t : Timing q s) : (hold s o q).elapsed<2^(hold s o q).start := by
  simp only [hold,Latch.start,h.limit]
  exact Nat.lt_of_le_of_lt t.late (Nat.lt_of_lt_of_le (by decide : 571<2^10)
    (Nat.pow_le_pow_right (by decide : 0<2) l))

theorem captured (h : Calibrated s) (r : Head s) (o : Nat) (mode : Mode)
    (u : a<6) (v : b<6) (z : c<6) :
    let q := route mode a b c
    (hold s o q).digit (give s q)=gate mode a b c :=
  computed h r mode u v z

theorem partner {d : Nat} (g : d<6) : (d ^^^ 1)<6 ∧ d ^^^ 1≠d :=
  (show ∀ i : Fin 6, (i.val ^^^ 1)<6 ∧ i.val ^^^ 1≠i.val by decide) ⟨d,g⟩

theorem fork (h : Holds s o w) (l : 10≤address o w.length) (r : Head s) (mode : Mode)
    (u : a<6) (v : b<6) (z : c<6) :
    let q := route mode a b c
    let p := hold s o q
    let y := give s q
    let d := gate mode a b c
    Timing q s ∧ (∀ j, (flip y).row j≠y.row j ↔ j= -2) ∧
      Visible p y d ∧ Visible p (flip y) (d ^^^ 1) ∧ (d ^^^ 1)≠d := by
  let q := route mode a b c
  have t : Timing q s := timing r mode u v z
  have e := captured h.good r o mode u v z
  dsimp only at e
  have g : gate mode a b c<6 := bounded mode u v
  refine ⟨t,only _,?_,?_,(partner g).2⟩
  · rw [←e]
    exact Latch.visible _ (h.good.after _) (room h l t) (e.symm ▸ g)
  have k : Calibrated (flip (give s q)) := calibrated_set h.good t.early _
  have b := (hold s o q).changed (give s q)
  rw [e] at b
  rw [←b]
  exact Latch.visible _ k (room h l t) (b.symm ▸ (partner g).1)

end Rule30.Two.Six.Valve.ALU

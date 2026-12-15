import Rule30.TwoSixValveRelaySeal

/-!
A physical intervention port for every arithmetic write. The
retained context omits the low sample. Even the unedited execution
runs the same two-bit closeout as the edited execution.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray.Field (Board)
open Log (Holds address)

structure Port where
  row : Board
  start : Nat
  mi : Bool
  hi : Bool

def port (s : Board) (o : Nat) (mode : Mode) (a b c : Nat) : Port :=
  let q := ALU.route mode a b c
  let k := ALU.hold s o q
  ⟨k.push (ALU.give s q),k.start,k.mi,k.hi⟩

def Port.input (p : Port) (e : Bool) := if e then touch p.row p.start else p.row
def Port.finish (p : Port) (e : Bool) := closeAt (p.input e) p.start p.mi p.hi
def value (d : Nat) (e : Bool) := if e then change d else d

theorem Port.exact (p : Port) (j : Int) :
    (p.input true).row j≠(p.input false).row j ↔ j=p.row.tap p.start := exactly ..

theorem Port.physical (p : Port) (e : Bool) :
    ∃ t, p.finish e=(p.input e).after t := ⟨_,rfl⟩

theorem values {d : Nat} (g : d<6) (e : Bool) : value d e<6 := by
  cases e
  · exact g
  · exact (ALU.partner g).1

variable {s : Board} {o a b c : Nat} {w : List Nat}

theorem wired (h : Holds s o w) (l : 10≤address o w.length) (r : Head s)
    (mode : Mode) (u : a<6) (v : b<6) (z : c<6) :
    let d := gate mode a b c
    port s o mode a b c=⟨Log.write s o d,address o w.length,d.testBit 1,d.testBit 2⟩ := by
  have p := ALU.put_eq h l r mode u v z
  have q := ALU.captured h.good r o mode u v z
  dsimp only at q ⊢
  rw [port,←p]
  congr 1
  · simp only [ALU.Latch.start,ALU.hold,h.limit]
  all_goals
    rw [←q,ALU.Latch.digit]
    generalize (ALU.give s (ALU.route mode a b c)).row (-2)=x
    generalize (ALU.hold s o (ALU.route mode a b c)).mi=y
    generalize (ALU.hold s o (ALU.route mode a b c)).hi=t
    cases x <;> cases y <;> cases t <;> decide

theorem usual (h : Holds s o w) (l : 10≤address o w.length) (r : Head s)
    (mode : Mode) (u : a<6) (v : b<6) (z : c<6) :
    (port s o mode a b c).finish false=ALU.put s o mode a b c := by
  have b : gate mode a b c<7 := Nat.lt_trans (bounded mode u v) (by decide)
  rw [wired h l r mode u v z,ALU.put_eq h l r mode u v z]
  exact idle (h.write b)

structure Result (s t : Board) (o : Nat) (w : List Nat) : Prop where
  head : Head t
  keep : ∀ j<o, t.read j=s.read j
  word : Holds t o w

theorem both (h : Holds s o w) (l : 10≤address o w.length) (r : Head s)
    (mode : Mode) (u : a<6) (v : b<6) (z : c<6) (e : Bool) :
    Result s ((port s o mode a b c).finish e) o (w++[value (gate mode a b c) e]) := by
  have g : gate mode a b c<6 := bounded mode u v
  have q := h.write (Nat.lt_trans g (by decide : 6<7))
  have t := r.after h.good (Log.delay s o (gate mode a b c))
  cases e
  · rw [usual h l r mode u v z,ALU.put_eq h l r mode u v z]
    exact ⟨t,fun j m => h.kept _ (by unfold address;omega),q⟩
  have f := opposite q t (by omega) g
  rw [wired h l r mode u v z]
  exact ⟨f.head,fun j m => (f.keep j (by unfold address;omega)).trans
    (h.kept _ (by unfold address;omega)),f.word⟩

end Rule30.Two.Six.Valve.Relay

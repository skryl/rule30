import Rule30.HiddenFollowUnaryCold

/-!
Transport a sampled bit to the next sample in exactly 3742 ticks.
The proof uses a single finite certificate per opcode and input
bit. All later opcodes stay on their original clocks.
-/
namespace Rule30.HiddenFollow.Phase.Unary
open HiddenTile
open Fir (view)
open Packet (Has evolve)
open Ruler (frame)

def Certified : Prop := ∀ a d, ∃ token, accepts a d token=true
def Ahead (x : Row) (j : Int) (p : Nat) (v : Program) :=
  Read x j p ∧ Tape x (j-1194) (p+13) v
def Live (x : Row) (j : Int) (d : Bool) (v : Program) :=
  Tap.Core x j d ∧ Tape x j 531 v

variable {x : Row} {j : Int} {d : Bool} {s : State} {p q t : Nat} {a : Op} {v : Program}

theorem Ahead.advance (h : Ahead (frame x t) j p v) (e : Border (frame x t) j p) :
    Ahead (frame x (t+1)) j (p+1) v :=
  ⟨h.1.next e,by rw [show p+1+13=p+13+1 by omega];exact h.2.advance h.1.west⟩

theorem Ahead.wait (h : Ahead x j p v) (e : ∀ i<t, Border (frame x i) j (p+i)) :
    Ahead (frame x t) j (p+t) v := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih => exact (ih (fun i l => e i (by omega))).advance (e t (by omega))

theorem Ahead.rephase (h : Ahead x j p v) (l : p%34=q%34) : Ahead x j q v := by
  refine ⟨?_,h.2.rephase (by omega)⟩
  have z := h.1
  rw [Read,Phase.body] at z ⊢
  rwa [l] at z

theorem Ahead.sample (h : Ahead x j s.phase v) (r : s.On x j) :
    Live (frame x (Tap.start s+1)) (j-1194) (Tap.value s) v := by
  obtain ⟨_,w⟩ := route (b:=true) r h.1 (Phase.verified s true)
  have l : Tap.start s+1≤s.cost true := by cases s <;> decide
  have e := h.2.wait (t:=Tap.start s+1) (fun i g => w i (by omega))
  exact ⟨Tap.enter r h.1,e.rephase (by cases s <;> decide)⟩

theorem Tape.ahead (h : Tape x j p v) : Ahead x (j-3789) (p+19) (tail v) := by
  refine ⟨h.head.2,?_⟩
  rw [show j-3789-1194=j-4983 by omega]
  exact h.rest

set_option exponentiation.threshold 3900 in
theorem Panel.travel (h : Panel x j (Tap.out d).phase a) (r : (Tap.out d).On x j)
    (ok : Certified) :
    (dest a d).On (frame x (duration a d)) (j-3789) ∧
    ∀ i<duration a d, Border (frame x i) (j-3789) ((Tap.out d).phase+19+i) := by
  have f : Has (view x (j-3789)) 0 3789 (body a (Tap.out d).phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (h i l).symm
  have u : Has (view x (j-3789)) (0+↑(3789:Nat)) (Tap.out d).width (Tap.out d).code := by
    intro i l
    rw [view,show j-3789+(0+↑(3789:Nat)+↑i)=j+↑i by omega]
    exact (r i l).symm
  obtain ⟨token,g⟩ := ok a d
  rw [accepts,Bool.and_eq_true] at g
  obtain ⟨b,w⟩ := (Seven.begin (f.append u)).advance g.2
  rw [Tap.plane] at b
  constructor
  · intro i l
    have y := b i l
    rw [Int.zero_add] at y
    exact y.symm
  intro i l
  refine ⟨evolve (seed a d) i,?_,cleared g.1 l⟩
  intro k e
  have z := w i l k e
  rw [Tap.plane] at z
  exact z

theorem Live.next (h : Live x j d v) (ok : Certified) :
    Live (frame x 3742) (j-4983) ((v 0).apply d) (tail v) := by
  obtain ⟨r,e⟩ := h.1.exit
  have m := (h.2.wait e).rephase (q:=(Tap.out d).phase) (by cases d <;> decide)
  obtain ⟨g,w⟩ := m.head.1.travel r ok
  obtain ⟨l,t,k⟩ := duration_ok (v 0) d
  have z := ((m.ahead.wait w).rephase l).sample g
  rw [←Ruler.add,←Ruler.add,t,k,show j-3789-1194=j-4983 by omega] at z
  exact z

theorem Live.write (h : Live x j d v) (b : Bool) :
    Live (Relay.put x (j+519) b) j b v := by
  refine ⟨h.1.write b,fun n => ⟨?_,?_⟩⟩
  · intro i l
    rw [Relay.put,if_neg (by omega)]
    exact (h.2 n).1 i l
  intro i l
  rw [Relay.put,if_neg (by omega)]
  exact (h.2 n).2 i l

end Rule30.HiddenFollow.Phase.Unary

import Rule30.PentaTollSwiftBootSoloRippleRun

/-! Finite tests from a carry-one packet. The measurements are
just raw site-4 bits at the packet dates. The emissions and carry
are derived from the physical theorems. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def make (y : Row) (b : Bool) (e : Row) : Row := fun i =>
  if i<0 then y i else if i<8 then (Five.packet (Key.burst.addr (true,b))).testBit i.toNat else e i
def row (b : Bool) (e : Row) := make p.tape b e
def trial (n : Nat) (b : Bool) (e : Row) := make (p.prepare (2*n)) b e

theorem start (b : Bool) (e : Row) : Active (row b e) ∧ row b e 5=true ∧ row b e 4=b := by
  have v : Five.Held (row b e) p.tape (Key.burst.addr (true,b)) := by
    constructor
    · intro i g;rw [row,make,if_pos g]
    intro i g
    rw [row,make,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  have f := EyeLatch.read (q:=true) (b:=b) v
  exact ⟨⟨_,_,v⟩,f.2.1,f.1⟩

def levels (x : Row) : List (Bool × Bool) → Prop
  | [] => True
  | u::us => x 4=u.1 ∧ flag x=u.2 ∧ levels (next x) us

def outputBits (q b r : Bool) :=
  (q ^^ b)::(if r then [true] else if q && b then [true,true,false] else [false])

def pass (q : Bool) (w : List Bool) : List (Bool × Bool) → Bool
  | [] => true
  | (b,r)::us => decide (w.take 2=[b,r]) &&
    pass (if r then q && b else true) (w.drop 2++outputBits q b r) us

variable {x y : Row} {s : List (Bool × Bool)}

theorem reads (h : Active x) (f : levels x s) (w : List Bool) :
    Valid x w s.length ↔ pass (x 5) w s=true := by
  induction s generalizing x w with
  | nil => simp [Valid,pass]
  | cons p us ih =>
    rcases p with ⟨b,r⟩
    obtain ⟨v,a,t⟩ := f
    change x 4=b at v
    change flag x=r at a
    rw [List.length_cons,stepV,pass,Bool.and_eq_true,decide_eq_true_eq,
      ih (status h).1 t,(status h).2.1,output h,v,a]
    rfl

theorem above (g : ∀i,-(139074:Int)*s.length≤i → x i=y i) : levels x s ↔ levels y s := by
  induction s generalizing x y with
  | nil => exact Iff.rfl
  | cons u us ih =>
    rw [List.length_cons] at g
    have f : ∀i,-(139074:Int)*us.length≤i → next x i=next y i := by
      intro i l
      exact cone g _ _ (by omega)
    rw [levels,levels,g _ (by omega),flag,flag,cone g 69537 4 (by omega),ih f]

theorem finite (b : Bool) (e : Row) (s : List (Bool × Bool)) :
    levels (trial s.length b e) s ↔ levels (row b e) s := by
  apply above
  intro i g
  rw [trial,row,make,make]
  split
  · exact (p.pins (2*s.length) i (by omega) (by omega)).symm
  rfl

theorem check {b : Bool} {e : Row} {w : List Bool}
    (g : levels (trial s.length b e) s) (v : pass true w s=true) :
    Valid (row b e) w s.length := by
  have h := start b e
  apply (reads h.1 ((finite b e _).mp g) w).mpr
  rw [h.2.1]
  exact v

def bar : Row := fun i=>decide (12≤i ∧ i≤18)
def four := [(false,false),(true,false),(false,true),(true,false),(true,true),(true,false)]
def Test := levels (trial four.length false bar) four

theorem Test.valid (h : Test) : Valid (row false bar) (code [false]) 6 :=
  check (s:=four) h (by decide +kernel)

theorem Test.ordered (h : Test) (n : Nat) (l : n≤4) :
    let x := row false bar
    pending x (code [false]) (time [false] n)=code (digits [false] n) ∧
      value (digits [false] n)=n := by
  have a : time [false] n≤6 := by
    have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have g := h.valid
  rw [show 6=time [false] n+(6-time [false] n) by omega] at g
  have m := ((compose _ _ (time [false] n) _).2.2.mp g).1
  have k := start false bar
  refine ⟨(boundary k.1 k.2.1 (by decide) n m).2.2,?_⟩
  rw [count,show value [false]=0 from rfl,Nat.zero_add]

theorem Test.final (h : Test) :
    pending (row false bar) (code [false]) 6=[false,true,false,true,true,false] := by
  have u : time [false] 4=6 := by decide +kernel
  have v := (h.ordered 4 (by decide)).1
  rw [u] at v
  exact v

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple

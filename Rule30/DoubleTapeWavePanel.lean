import Rule30.DoubleTapeWaveRays

/-! The actual joint-zero wire of a geometric comparison and an
arbitrary natural operand rewrites every sufficiently low ray.
In particular each sufficiently deep raw carry digit receives
a physical conditional toggle. One later command edit reverses
this action on every ray below its three-stage initialization. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Direction.Cascade (Armed timed stream syncBase)
open Transit.Front (Rays)
set_option Elab.async false

def operand (b : Nat) := Direction.Cascade.digits b (Direction.Cascade.width b)
def line (b : Nat) : Int := 200-16*Direction.Cascade.width b
def answer (x : Row) (b n : Nat) := frame x (Direction.Cascade.clock n (Direction.Cascade.width b))

def Contact (x : Row) (j : Int) (q : Bool) :=
  Tail x j ∧ x j=q ∧
    ∃ r, Rays x 808 r ∧
    ∀ k, let y := frame x (8*k)
         let i := j-16*k
         let z := Direction.Cascade.force y i (!q)
         y i=q ∧ z i=(!q) ∧ (∀ u≠i, z u=y u) ∧
         ∃ d₀, ∀ d≥d₀,
           Store y (r d) (date i (r d)) (prior (slot i (r d))) (enable (slot i (r d)) q) ∧
           Changed y z (r d) (date i (r d))

variable {x : Row} {j a c s : Int} {p n m b : Nat}

theorem Tail.contactAll (h : Tail x j) (e : Edges x a s c p) : Contact x j (x j) := by
  obtain ⟨r,g,_⟩ := e.rays
  refine ⟨h,rfl,r,g,?_⟩
  intro k
  obtain ⟨f,eq⟩ := h.shift k
  have edit := h.edit k
  dsimp only at edit ⊢
  rw [eq] at edit
  let i := j-16*k
  refine ⟨eq,edit.2.1,edit.2.2.1,(r 0-i+49).toNat,?_⟩
  intro d hd
  have lo : r d<i-48 := by have := g.upper d;omega
  have gate := f.write lo
  rw [eq] at gate
  exact ⟨gate,edit.2.2.2 _ lo⟩

theorem armed (h : Armed x (operand b) n m) (le : n≤m) :
    Tail (answer x b n) (line b) ∧ answer x b n (line b)=decide (n=m ∧ b=0) := by
  have run := h.run le (Direction.Cascade.width b) (Nat.le_refl _)
  rw [answer,Direction.Cascade.clock,Ruler.add]
  refine ⟨?_,run.2.2.1⟩
  intro k
  have t := h.train le k
  have count : (operand b).length=Direction.Cascade.width b := Direction.Cascade.digits.length _ _
  have tail := (t.tail (k:=Direction.Cascade.width b) (by rw [List.length_append,count];omega)).1
  rw [←count,List.drop_left,count] at tail
  exact tail

theorem armedLower (h : Armed x (operand b) n m) (le : n≤m) (i : Int)
    (hi : i<syncBase 200 (Direction.Cascade.width b)-16*Direction.Cascade.width b) :
    answer x b n i=Direction.Cascade.profile (line b) i := by
  have low := (h.launch le).2.2
  rw [answer,Direction.Cascade.clock,Ruler.add,line,←march 200 (Direction.Cascade.width b) i (by unfold syncBase at hi;omega)]
  apply light_cone
  intro u _ top
  have hi' : u<syncBase 200 (Direction.Cascade.width b) := by omega
  rw [low u (by unfold syncBase at hi';omega),stream.outside _ _ _ (by
    unfold operand;rw [Direction.Cascade.digits.length];exact hi')]

theorem contact (h : Armed x (operand b) n m) (le : n≤m)
    (hi : ∀ i>c, x i=stock 1928 i) :
    Contact (answer x b n) (line b) (decide (n=m ∧ b=0)) := by
  have upper (j : Int) (hj : j>c) :
      answer x b n j=stock (1928+Direction.Cascade.clock n (Direction.Cascade.width b)) j := by
    rw [answer,Ruler.same (a:=c+1) (x:=x) (y:=stock 1928) (fun _ hi' => hi _ (by omega))
      _ _ (by omega),DoubleTape.phase]
  obtain ⟨f,eq⟩ := armed h le
  rw [←eq]
  exact f.contactAll (a:=line b) (s:=syncBase 200 (Direction.Cascade.width b)-16*Direction.Cascade.width b)
    (c:=c) (p:=1928+Direction.Cascade.clock n (Direction.Cascade.width b)) ⟨armedLower h le,upper⟩

theorem high (b n m : Nat) (i : Int) (hi : i>Direction.Cascade.marker (2*m)) :
    timed (operand b) n m i=stock 1928 i := by
  rw [timed,clear,if_neg (by omega),Direction.Cascade.quiet.upper _ _ _
    (by unfold Direction.Cascade.marker at hi;omega),
    Direction.Cascade.base,if_neg (by unfold Direction.Cascade.marker at hi;omega)]

theorem launch (b n m : Nat) (le : n≤m) :
    Contact (answer (timed (operand b) n m) b n) (line b) (decide (n=m ∧ b=0)) :=
  contact (timed.ready _ _ _) le (high b n m)

/-- This comparison changes only one bit in the initial row.
The two carry-ray sequences may differ. The toggles are compared
at identical dates and sites on every sufficiently low ray. -/
theorem compare (n m : Nat) (lt : n<m) :
    let x := timed (operand 0) n m
    let i := Direction.Cascade.marker (2*n)
    let y := clear x i
    let z := answer x 0 n
    let w := answer y 0 n
    x i=true ∧ y i=false ∧ (∀ u≠i, y u=x u) ∧
    Contact z (line 0) false ∧ Contact w (line 0) true ∧
    ∀ r<line 0-48, Changed z w r (date (line 0) r) := by
  obtain ⟨e,f⟩ := timed.shorten (operand 0) n m lt
  have u := launch 0 n m (Nat.le_of_lt lt)
  rw [decide_eq_false (by omega : ¬(n=m ∧ 0=0))] at u
  have v := contact f (Nat.le_refl n) (c:=Direction.Cascade.marker (2*m))
    (fun i hi => (if_neg (by unfold Direction.Cascade.marker at *;omega)).trans (high 0 n m i hi))
  rw [decide_eq_true (show n=n ∧ 0=0 from ⟨rfl,rfl⟩)] at v
  refine ⟨e,if_pos rfl,fun _ ne => if_neg ne,u,v,?_⟩
  intro r lo
  apply u.1.contact v.1 _ lo
  rw [u.2.1,v.2.1]
  decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave

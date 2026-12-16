import Rule30.MovingReelThreadPairStep

/-!
Two initially independent literal cells enter the register in
two blocks. The cells east of the finite input are blank.
-/
namespace Rule30.MovingReel.ThreadPair
open March (joined cropped)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def select (a b : Bool) : Slot :=
  match a,b with
  | false,false => .low
  | true,false => .first
  | false,true => .second
  | true,true => .both

def source (a b : Bool) : Nat := 0x1d12+64*a.toNat+4*b.toNat
def middle (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x1ae997cce
  | true,false => 0x1479856ce
  | false,true => 0x1476f570e
  | true,true => 0x9921680e

def seed (a b : Bool) : Row := fun j=>
  if j< -1 then field j else if j=5 then a else if j=1 then b else
    if j<12 then (0x1d12:Nat).testBit (j+1).toNat else false

def feed (n x : Nat) : Nat → Nat
  | 0 => head+2^18*x
  | i+1 => Center.driven (feed n x i) (west.testBit i)%2^(18+n-(i+1))

def valid (n x m y : Nat) : Bool :=
  decide (21≤n ∧ m≤18+n-39 ∧ feed n x 39%2^m=y) &&
  (List.range 39).all (fun j=>west.testBit j || ((feed n x j).testBit 0 == east.testBit j))

set_option maxHeartbeats 4500000
set_option maxRecDepth 4000

theorem check (a b : Bool) :
    valid 54 (source a b) 33 (middle a b)=true ∧
    valid 33 (middle a b) (size (select a b)) (token (select a b))=true := by
  cases a <;> cases b <;> decide +kernel

theorem load {n x m y : Nat} {z : Row} (e : valid n x m y=true) (w : West z)
    (a : word z (-1) n=x) : West (view (run z 39) (-18)) ∧
    word (view (run z 39) (-18)) (-1) m=y := by
  rw [valid,Bool.and_eq_true] at e
  obtain ⟨n0,l,g⟩ := of_decide_eq_true e.1
  have h := pass false w (fun v i=>word v (-19) (18+n-i)=feed n x i) (by
    intro q
    rw [Nat.sub_zero,joined,q,show (-19:Int)+↑(18:Nat)= -1 by decide,a,feed]) (by
    intro v i r h s
    change word v (-19) (18+n-i)=feed n x i at h
    constructor
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp e.2 i (List.mem_range.mpr r)) with t|t
      · exact .inl t
      right
      rw [beq_iff_eq,←h,Center.word_bit _ _ (by omega : 0<18+n-i)] at t
      exact t
    change word (step (act false i v)) (-19) (18+n-(i+1))=feed n x (i+1)
    rw [act,if_neg (by simp),show (-19:Int)= -20+1 by decide,Center.Masks.word_next,s,
      show (-20:Int)+1= -19 by decide,show 18+n-(i+1)+1=18+n-i by omega,h,feed])
  have d := h.2 39 (by decide)
  rw [after,normal] at h
  change word (evolve z false 39) (-19) (18+n-39)=feed n x 39 at d
  rw [normal] at d
  refine ⟨h.1,?_⟩
  rw [Center.words_equal (y:=run z 39) (b:= -19) (fun i _=>by rw [view];congr 1;omega),
    ←cropped _ _ _ _ l,d,g]

def installed (a b : Bool) := view (run (seed a b) 78) (-36)

theorem initial (a b : Bool) : Live (installed a b) (select a b) := by
  have h : West (seed a b) := fun j l=>by rw [seed,if_pos l]
  have u : word (seed a b) (-1) 54=source a b := by
    cases a <;> cases b <;> decide +kernel
  have r := load (check a b).1 h u
  have f := load (check a b).2 r.1 r.2
  rw [show view (run (view (run (seed a b) 39) (-18)) 39) (-18)=installed a b by
    funext j
    rw [installed,view_run,view,view,view,←run_add,
      show (-18:Int)+(-18+j)= -36+j by omega]] at f
  exact ⟨f.1,f.2⟩

theorem inputs (a b : Bool) : seed a b 5=a ∧ seed a b 1=b := by simp [seed]

theorem independent (a b c d : Bool) (j : Int) (p : j≠5) (q : j≠1) :
    seed a b j=seed c d j := by simp only [seed,if_neg p,if_neg q]

theorem blank (a b : Bool) (j : Int) (l : 12≤j) : seed a b j=false := by
  simp [seed,show ¬j< -1 by omega,show j≠5 by omega,show j≠1 by omega,show ¬j<12 by omega]

end Rule30.MovingReel.ThreadPair

import Rule30.MovingReelThreadTrioStep

/-!
Three independent literal cells enter the register after nine
blocks. The encoding at the first stable block is a permutation.
-/
namespace Rule30.MovingReel.ThreadTrio
open March (joined cropped)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)

def encode : Slot → Slot
  | (false,false,false) => (true,false,true)
  | (true,false,false) => (false,false,false)
  | (false,true,false) => (true,true,false)
  | (true,true,false) => (false,true,false)
  | (false,false,true) => (false,false,true)
  | (true,false,true) => (true,false,false)
  | (false,true,true) => (true,true,true)
  | (true,true,true) => (false,true,true)

def decode : Slot → Slot
  | (false,false,false) => (true,false,false)
  | (true,false,false) => (true,false,true)
  | (false,true,false) => (true,true,false)
  | (true,true,false) => (false,true,false)
  | (false,false,true) => (false,false,true)
  | (true,false,true) => (false,false,false)
  | (false,true,true) => (true,true,true)
  | (true,true,true) => (false,true,true)

theorem forward (s : Slot) : decode (encode s)=s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem backward (s : Slot) : encode (decode s)=s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def source (s : Slot) : Nat := 0x10af86+s.1.toNat+8*s.2.1.toNat+16*s.2.2.toNat

def seed (s : Slot) : Row := fun j=>
  if j< -1 then field j else if j= -1 then s.1 else if j=2 then s.2.1 else
  if j=3 then s.2.2 else if j<20 then (0x10af86:Nat).testBit (j+1).toNat else false

def feed (n x : Nat) : Nat → Nat
  | 0 => head+2^18*x
  | i+1 => Center.driven (feed n x i) (west.testBit i)%2^(18+n-(i+1))

def valid (n x m y : Nat) : Bool :=
  decide (21≤n ∧ m≤18+n-39 ∧ feed n x 39%2^m=y) &&
  (List.range 39).all (fun j=>west.testBit j || ((feed n x j).testBit 0 == east.testBit j))

def volume (n : Nat) := 53+21*n

def trace (y : Nat) : Nat → Nat → Bool
  | 0,x => x==y
  | k+1,x =>
    let m := volume k
    let n := volume (k+1)
    let z := feed n x 39
    valid n x m z && trace y k z

set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem check (s : Slot) : trace (token (encode s) 53) 9 (source s)=true := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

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

theorem supply {n x y : Nat} {z : Row}
    (h : trace y n x=true) (w : West z) (g : word z (-1) (volume n)=x) :
    West (view (run z (39*n)) (-18*↑n)) ∧
      word (view (run z (39*n)) (-18*↑n)) (-1) 53=y := by
  induction n generalizing z x with
  | zero =>
    rw [trace,beq_iff_eq] at h
    rw [show view (run z (39*0)) (-18*↑(0:Nat))=z by funext j;simp [view,run]]
    exact ⟨w,h ▸ g⟩
  | succ n ih =>
    rw [trace,Bool.and_eq_true] at h
    have r := load h.1 w g
    have f := ih h.2 r.1 r.2
    rw [show view (run (view (run z 39) (-18)) (39*n)) (-18*↑n)=
        view (run z (39*(n+1))) (-18*↑(n+1)) by
      funext j
      rw [view_run,view,view,view,←run_add,Nat.mul_succ,Nat.add_comm 39,
        show (-18:Int)+(-18*↑n+j)= -18*↑(n+1)+j by omega]] at f
    exact f

def installed (s : Slot) := view (run (seed s) 351) (-162)

theorem westSeed (s : Slot) : West (seed s) := fun j l=>by rw [seed,if_pos l]

theorem dataSeed (s : Slot) : word (seed s) (-1) (volume 9)=source s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem initial (s : Slot) : Live (installed s) (encode s) 53 := by
  have h := supply (check s) (westSeed s) (dataSeed s)
  exact ⟨h.1,h.2⟩

theorem inputs (s : Slot) :
    seed s (-1)=s.1 ∧ seed s 2=s.2.1 ∧ seed s 3=s.2.2 := by simp [seed]

theorem independent (s t : Slot) (j : Int) (p : j≠ -1) (q : j≠2) (r : j≠3) :
    seed s j=seed t j := by simp only [seed,if_neg p,if_neg q,if_neg r]

theorem blank (s : Slot) (j : Int) (l : 20≤j) : seed s j=false := by
  simp [seed,show ¬j< -1 by omega,show j≠ -1 by omega,show j≠2 by omega,
    show j≠3 by omega,show ¬j<20 by omega]

end Rule30.MovingReel.ThreadTrio

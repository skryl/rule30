import Rule30.LampStopBorrowToggleWrite

/-!
The physical installation uses only the current command. Its west is
identical for either initial bit and contains no running state. The
proof of execution interprets the four actual records in each slot.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 1500000

abbrev Input := Nat → Cmd

def operation (c : Cmd) (i : Fin 4) : Word × Word :=
  (if i.val=0 then initial false else part c false (i-1),part c false i)

def deck (f : Input) : Deck := fun n => operation (f (n/4)) (phase n)
def load (f : Input) (s : Bool) := face (initial s) (stock (deck f) 0)

def value (f : Input) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => (f k).apply (value f s k)

def record (f : Input) (s : Bool) : Source
  | 0 => initial s
  | n+1 => part (f (n/4)) (value f s (n/4)) (phase n)

variable {x : Row} {f : Input} {s : Bool} {p n : Nat}

theorem legal (f : Input) (s : Bool) : Legal (record f s) := by
  intro n
  cases n
  · exact Toggle.valid false s 3
  exact legalPart _ _ _

theorem segment (f : Input) (s : Bool) (k : Nat) (i : Fin 4) :
    record f s (4*k+i.val+1)=part (f k) (value f s k) i := by
  rw [record,show (4*k+i.val)/4=k by omega,
      show phase (4*k+i.val)=i by apply Fin.ext;change (4*k+i.val)%4=i.val;omega]

theorem previous (f : Input) (s : Bool) (k : Nat) :
    ∃u d,record f s (4*k)=pulse u d 3 ∧ value f s k=(d ^^ u) := by
  cases k with
  | zero => exact ⟨false,s,rfl,by cases s <;> rfl⟩
  | succ k =>
    rw [show 4*(k+1)=4*k+3+1 by omega,
      show record f s (4*k+3+1)=_ from segment f s k 3,value]
    generalize f k=c
    rcases c with ⟨_|_,d⟩
    · exact ⟨d,_,rfl,by cases value f s k <;> rfl⟩
    exact ⟨false,d,rfl,by cases value f s k <;> cases d <;> rfl⟩

theorem aligned (f : Input) (s : Bool) : Aligned (deck f) (record f s) := by
  intro n
  let k := n/4
  rw [deck,operation,record]
  by_cases a : n=4*k
  · have e : phase n=0 := by apply Fin.ext;change n%4=0;omega
    rw [e,show n/4=k from rfl]
    change Link (initial false) (record f s n) (part (f k) false 0) (part (f k) (value f s k) 0)
    obtain ⟨u,d,z,w⟩ := previous f s k
    rw [show record f s n=pulse u d 3 by rw [a,z],start,start,w]
    exact Toggle.first _ _ _ (returns u d)
  have b : (phase n).val≠0 := by unfold phase;dsimp;unfold k at a;omega
  let i : Fin 4 := ⟨n%4-1,by omega⟩
  have l : i.val<3 := by unfold i;dsimp;omega
  have p : phase n=i+1 := by
    apply Fin.ext
    change n%4=((n%4-1)+1)%4
    unfold k at a
    omega
  have q : n=4*k+i.val+1 := by unfold i k at *;dsimp;omega
  rw [if_neg b,p,show i+1-1=i by omega,
    show record f s n=part (f k) (value f s k) i by rw [q,segment]]
  exact inner (f k) (value f s k) i l

theorem execute (h : Fits x (load f s)) (k : Nat) :
    Fits (run x (24*k)) (face (record f s k) (stock (deck f) k)) :=
  (aligned f s).run (legal f s) h k

theorem read (h : Fits x (load f s)) (k : Nat) :
    Strip (run x (24*k)) (-23) 24 (record f s k).bits := by
  intro i l
  rw [execute h k _ (by omega)]
  exact face_sites _ _ _ l

theorem register (h : Fits x (load f s)) (k : Nat) :
    run x (96*k) (-19)=value f s k := by
  have d := read h (4*k) 4 (by decide)
  obtain ⟨u,z,p,q⟩ := previous f s k
  rw [show 24*(4*k)=96*k by omega,p] at d
  rw [q]
  exact d.trans (by cases z <;> cases u <;> rfl)

theorem periodic (l : 0<p) (a : ∀k,n≤k → f (k+p)=f k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(96*(n+p)) ∧
      ∀i : Int,i≤ -48-↑b → ∀s r,load f s (i-↑q)=load f r i := by
  have cycle : ∀k,4*n≤k → deck f (k+4*p)=deck f k := by
    intro i l
    rw [deck,deck,show (i+4*p)/4=i/4+p by omega,a _ (by omega),
      show phase (i+4*p)=phase i by apply Fin.ext;unfold phase;dsimp;omega]
  obtain ⟨b,q,r,w,t⟩ := (aligned f false).fixed (legal f false) (by omega : 0<4*p) cycle
  rw [show 24*(4*n+4*p)=96*(n+p) by omega] at w
  refine ⟨b,q,r,w,?_⟩
  intro i e s z
  rw [load,load,face,face,if_pos (by omega),if_pos (by omega)]
  exact t i e

end Rule30.LampStop.Borrow.Toggle.Write

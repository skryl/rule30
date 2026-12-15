import Rule30.CompassBellApertureSevenSoundPortMeetRead

/-! Two ordinary runs of the same four-phase cyclic tag program.
At every command up to and including the first exhaustion, both
heads, both tapes and both appends agree with their physical reads.
The reference dates are conclusions about the cursor. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Spool (Q program)

def source (k : Nat) := iterateSource CTS.next (CTS.initial program (Spool.stack k))
def done (x : Row) := vacant x false || vacant x true
def wait (x : Row) := if done x then 0 else if mode x=.d then 1674 else 1
def scan (x : Row) : Nat → Nat
  | 0 => 193
  | i+1 =>
    let t := scan x i
    t + wait (run x t)

variable {m n j k i : Nat} {q : Q}

theorem lap (h : j≤k) : source k (4*j)=Spool.state .a 0 (k-j) false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 4*(j+1)=4*j+4 by omega,source,Spool.sourceAdd]
    have a := ih (by omega)
    unfold source at a
    rw [a,show k-j=k-(j+1)+1 by omega,
      iterateSource,Spool.push,iterateSource,Spool.shift,iterateSource,Spool.skip,
      iterateSource,Spool.consume]
    rfl

theorem sourceAt (h : j≤k) (d : q=.a ∨ j<k) :
    source k (4*j+delay q)=Spool.state q 0 (k-j) false := by
  rcases d with rfl | l
  · exact lap h
  have a := lap h
  unfold source at a ⊢
  rw [Spool.sourceAdd,a,show k-j=k-j-1+1 by omega]
  cases q <;> simp only [delay,iterateSource,Spool.push,Spool.shift,Spool.skip]

theorem pace (a : j<m) (b : j<n) (q : Q) :
    wait (run (row m n) (atTime j q))=(if q=.d then 1674 else 1) := by
  have v : Valid m n j q := ⟨by omega,by omega,.inr ⟨a,b⟩⟩
  have u := (pins v).1
  have g : run (row m n) (atTime j .a) 7=false := by
    have f := zero (Nat.le_of_lt a) (Nat.le_of_lt b) false
    rw [show decide (rank false m n=j)=false by simp [rank];omega] at f
    exact f
  have e : run (row m n) (atTime j .a) 16=false := by
    have f := zero (Nat.le_of_lt a) (Nat.le_of_lt b) true
    rw [show decide (rank true m n=j)=false by simp [rank];omega] at f
    exact f
  cases q <;> simp only [wait,done,vacant,ready,u,show port false=7 by rfl,
    show port true=16 by rfl,g,e] <;> rfl

theorem cycle (a : j<m) (b : j<n) (t : scan (row m n) (4*j)=date j) :
    scan (row m n) (4*(j+1))=date (j+1) ∧
    ∀q,scan (row m n) (4*j+delay q)=atTime j q := by
  have p := pace a b .a
  have r := pace a b .b
  have s := pace a b .c
  have z := pace a b .d
  have f : scan (row m n) (4*j+1)=atTime j .b := by
    rw [scan,t];exact congrArg (date j+·) p
  have g : scan (row m n) (4*j+2)=atTime j .c := by
    rw [scan,f,r];rfl
  have h : scan (row m n) (4*j+3)=atTime j .d := by
    rw [scan,g,s];rfl
  refine ⟨?_,?_⟩
  · rw [show 4*(j+1)=4*j+3+1 by omega,scan,h,z]
    simp only [atTime,date,delay,if_true];omega
  rintro (_|_|_|_)
  · exact t
  · exact f
  · exact g
  exact h

theorem stamp (h : j≤m) (l : j≤n) : scan (row m n) (4*j)=date j := by
  induction j with
  | zero => rfl
  | succ j ih => exact (cycle (by omega) (by omega) (ih (by omega) (by omega))).1

theorem seen (v : Valid m n j q) :
    scan (row m n) (4*j+delay q)=atTime j q := by
  have e := stamp v.1 v.2.1
  rcases v.2.2 with rfl | ⟨a,b⟩
  · exact e
  exact (cycle a b e).2 q

theorem indexed (h : i≤4*m) (l : i≤4*n) :
    ∃j q, Valid m n j q ∧ i=4*j+delay q := by
  have t : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases t with e|e|e|e
  · exact ⟨i/4,.a,⟨by omega,by omega,.inl rfl⟩,by simp only [delay];omega⟩
  · exact ⟨i/4,.b,⟨by omega,by omega,.inr ⟨by omega,by omega⟩⟩,by simp only [delay];omega⟩
  · exact ⟨i/4,.c,⟨by omega,by omega,.inr ⟨by omega,by omega⟩⟩,by simp only [delay];omega⟩
  exact ⟨i/4,.d,⟨by omega,by omega,.inr ⟨by omega,by omega⟩⟩,by simp only [delay];omega⟩

theorem full (h : i≤4*m) (l : i≤4*n) (z : Bool) :
    let x := row m n
    Correct (run x (scan x i)) z (source (rank z m n) i) := by
  obtain ⟨j,q,v,rfl⟩ := indexed h l
  dsimp only
  rw [seen v,sourceAt (j:=j) (q:=q)]
  · exact correct v z
  · cases z
    · exact v.1
    exact v.2.1
  rcases v.2.2 with rfl | ⟨a,b⟩
  · exact .inl rfl
  cases z
  · exact .inr a
  exact .inr b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet

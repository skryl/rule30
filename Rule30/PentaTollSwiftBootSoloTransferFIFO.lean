import Rule30.PentaTollSwiftBootSoloTransferWord

/-! Literal queue interpretation of the transfer station. A turn may
append no symbols. The ordered head test alone suffices, even when
the returned prefix ends partway through a block. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def pending (x : Row) (j : Nat) (seed : List Bool) : Nat → List Bool
  | 0 => seed
  | n+1 => (pending x j seed n).tail ++ send x (j+n)

def Valid (x : Row) (j : Nat) (seed : List Bool) (n : Nat) :=
  ∀r,r<n → (pending x j seed r).head?=some (seen x (j+r))

def duration (a b : Nat) := width a b * a+2
def Ordered (x : Row) (j a b : Nat) := Valid x j (word a b) (duration a b)

theorem compose (x : Row) (j : Nat) (seed : List Bool) (m n : Nat) :
    pending x j seed (m+n)=pending x (j+m) (pending x j seed m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=m+n+1 by omega,pending,ih,pending,Nat.add_assoc]

theorem split (x : Row) (j : Nat) (seed : List Bool) (m n : Nat) :
    Valid x j seed (m+n) ↔ Valid x j seed m ∧ Valid x (j+m) (pending x j seed m) n := by
  constructor
  · intro v
    refine ⟨fun i l=>v i (by omega),?_⟩
    intro i l
    rw [←compose,Nat.add_assoc]
    exact v _ (by omega)
  rintro ⟨s,t⟩ i l
  by_cases h : i<m
  · exact s i h
  have f := t (i-m) (by omega)
  rw [←compose,Nat.add_assoc,show m+(i-m)=i by omega] at f
  exact f

theorem block (x : Row) (j : Nat) (w rest : List Bool) :
    (Valid x j (w++rest) w.length ↔ segment (seen x) j w.length=w) ∧
    pending x j (w++rest) w.length=rest++pulses x j w.length := by
  induction w generalizing j rest with
  | nil =>
    simp only [List.nil_append,List.length_nil,segment,pending,pulses,List.append_nil]
    exact ⟨⟨fun _=>True.intro,fun _ i l=>by omega⟩,True.intro⟩
  | cons a w ih =>
    have h : pending x j ((a::w)++rest) 1=w++(rest++send x j) := by
      rw [pending,pending,List.cons_append,List.tail_cons,List.append_assoc,Nat.add_zero]
    have g : Valid x j ((a::w)++rest) 1 ↔ seen x j=a := by
      constructor
      · intro v
        have z := v 0 (by decide)
        exact (Option.some.inj z).symm
      intro z i l
      rw [show i=0 by omega,Nat.add_zero,z]
      rfl
    obtain ⟨u,v⟩ := ih (j+1) (rest++send x j)
    rw [List.length_cons]
    constructor
    · rw [show w.length+1=1+w.length by omega,split,h,g,u,
        show 1+w.length=w.length+1 by omega,segment,List.cons.injEq]
    rw [show w.length+1=1+w.length by omega,compose,h,v,
      show 1+w.length=w.length+1 by omega,pulses,List.append_assoc]

theorem time (a b : Nat) : duration (a+1) b=width (a+1) b+duration a (b+1) := by
  rw [duration,duration,length,Nat.mul_succ]
  omega

variable {x : Row} {j a b : Nat}

theorem update (h : Live x) (t : q x j=false) (f : Starts x j (a+1) b) :
    pending x j (word (a+1) b) (width (a+1) b)=word a (b+1) := by
  have g := (block x j (word (a+1) b) []).2
  rw [List.append_nil,List.nil_append,size,f.send h t] at g
  exact g

theorem ordered (h : Live x) (t : q x j=false) :
    Ordered x j (a+1) b ↔ Starts x j (a+1) b ∧ Ordered x (j+width (a+1) b) a (b+1) := by
  have g := (block x j (word (a+1) b) []).1
  rw [List.append_nil,size,terms] at g
  rw [Ordered,time,split,g]
  apply and_congr_right
  intro f
  rw [update h t f]
  rfl

theorem terminal (x : Row) (j b : Nat) :
    Ordered x j 0 b ↔ seen x j=false ∧ seen x (j+1)=false := by
  have g := (block x j [false,false] (Down.word (b+1))).1
  change Ordered x j 0 b ↔ [seen x j,seen x (j+1)]=[false,false] at g
  simpa only [List.cons.injEq,and_true] using g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer

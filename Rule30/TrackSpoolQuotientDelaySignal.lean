import Rule30.TrackSpoolQuotientDelayMount

/-!
A fixed phase adapter exposes the weighted pulse at any chosen seam.
Padding depends on the number and weights of the slots, never their
data bits. At most 33 extra zero-weight slots suffice.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open Bridge (Arrival)

def padding (v : Code) := (5*(22+shift v))%34
def tail (v : Code) : Code := List.replicate (padding v) (0,false)
def pack (v : Code) := v++tail v
def age (v : Code) := 1876+base (pack v)
def top (j : Int) (v : Code) := j+↑(width (pack v))
def signal (x : Row) (j : Int) (v : Code) := load x (top j v) (pack v)

theorem blank (n : Nat) :
    bound (List.replicate n (0,false))=0 ∧ sum (List.replicate n (0,false))=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ,bound,sum,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem size (v : Code) :
    bound (pack v)=bound v ∧ sum (pack v)=sum v ∧ (46+shift (pack v))%34=24 := by
  obtain ⟨_,e,_,c,d,_⟩ := add v (tail v)
  obtain ⟨a,b⟩ := blank (padding v)
  have l := (metrics (tail v)).2.1
  unfold tail at l
  rw [List.length_replicate,a] at l
  unfold pack tail at *
  rw [c,d,e,a,b,l]
  unfold padding
  exact ⟨rfl,rfl,by omega⟩

theorem dimensions (v : Code) :
    shift v=61*v.length+4050*bound v ∧
    width (pack v)=8649*(v.length+padding v)+555930*bound v ∧
    age v=1876+(6467*(v.length+padding v)+415170*bound v) := by
  have e := metrics (pack v)
  have a : (pack v).length=v.length+padding v := by
    rw [pack,List.length_append,tail,List.length_replicate]
  rw [(size v).1,a] at e
  exact ⟨(metrics v).2.1,e.1,by rw [age,e.2.2]⟩

theorem mounted_at (x : Row) (j : Int) (v : Code) :
    Pulse (signal x j v) (top j v) 46 1854 ∧
      Placed (signal x j v) (top j v) 46 (pack v) :=
  loaded x (top j v) (pack v)

theorem arrives (x : Row) (j : Int) (v : Code) :
    Arrival (signal x j v) j 24 .low (age v+3060*(bound v-sum v)) := by
  obtain ⟨a,b⟩ := mounted_at x j v
  have h := onward a b
  obtain ⟨c,d,e⟩ := size v
  rw [Pulse,top,Int.add_sub_cancel,cost,c,d,
    show 1854+(base (pack v)+3060*(bound v-sum v))+22=age v+3060*(bound v-sum v) by
      unfold age;omega] at h
  refine ⟨?_,h.2.1,by have := h.2.2;omega⟩
  intro i l
  exact (h.1 i l).rephase (by omega)

theorem left (x : Row) (j : Int) (v : Code) (i : Int) (l : i<j) :
    signal x j v i=x i := intact x _ _ _ (by unfold top;omega)

theorem right (x : Row) (j : Int) (v : Code) (i : Int) (l : top j v+2521≤i) :
    signal x j v i=false := quiet x _ _ _ l

theorem split_run (x : Row) (j : Int) (u v : Code) :
    let y := signal x j (u++v)
    let i := top j (u++v)-↑(width u)
    let t := 1854+cost u
    Pulse y i (46+shift u) t ∧ Placed y i (46+shift u) (v++tail (u++v)) := by
  obtain ⟨a,b⟩ := mounted_at x j (u++v)
  conv at b => arg 4;rw [pack,List.append_assoc]
  exact split a b

end Rule30.TrackSpool.Quotient.Delay

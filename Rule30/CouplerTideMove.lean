import Rule30.CouplerTideClock

/-! The same resident reader sees all commands including the
second generation and the productive cycle. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

variable (n : Nat) (empty b : Bool)

theorem compare (i j : Nat) (g : b=true → j≤finish n) (l : i<j) :
    atTick n b i<atTick n b j :=
  Nat.mul_lt_mul_of_pos_left (Binary.earlier (loaded n false b) rfl
    (available n b j g) l) (by decide)

theorem age (j : Nat) (g : b=true → j≤finish n) :
    base n b+units n b j=Binary.age j (source n b j).tape :=
  (Binary.reaches (fields n false b).2.2 (available n b j g)).2.1

theorem unique (i k : Nat) (w : Word) (g : b=true → i≤finish n) :
    Binary.parse (clock n empty b) 3 (Ruler.frame (board n empty b) (atTick n b i)) k w=true ↔
    k=i ∧ w=(source n b i).tape := by
  obtain ⟨_,a,l⟩ := Binary.reaches (fields n empty b).2.2 (available n b i g)
  rw [←follows]
  exact (Binary.parsed _ a l _ _).trans (by rw [eq_comm (a:=i)];rfl)

theorem move (i : Nat) (g : b=true → i<finish n) :
    let c := clock n empty b
    let y := Ruler.frame (board n empty b) (atTick n b i)
    let s := source n b i
    Binary.State c s (units n b i) ∧ Binary.parse c 3 y i s.tape=true ∧
    ∃ u,0<u ∧ (∀ d,Binary.Move c [2,1] y d ↔ d=u) ∧
      atTick n b i+11*u=atTick n b (i+1) ∧ Binary.State c (next s) (units n b (i+1)) := by
  obtain ⟨p,a,u,r,l,z,v⟩ := Binary.move (loaded n empty b) (fields n empty b).2.2
    (available n b (i+1) (fun h => g h))
  rw [z] at v
  refine ⟨p,a,u,r,l,?_,v⟩
  rw [atTick,atTick,units,←z,Nat.mul_add]

theorem terminal :
    let c := clock n empty true
    let y := Ruler.frame (board n empty true) (atTick n true (finish n))
    (∀ k w,Binary.parse c 3 y k w=true ↔ k=finish n ∧ w=[]) ∧
    ∀ t,¬Binary.Move c [2,1] y t := by
  have z (k : Nat) (w : Word) := unique n empty true (finish n) k w (by simp)
  have p (k : Nat) (w : Word) :
      Binary.parse (clock n empty true) 3
        (Ruler.frame (board n empty true) (atTick n true (finish n))) k w=true ↔
        k=finish n ∧ w=[] := by
    rw [z,(finite n).2.2]
    rfl
  refine ⟨p,?_⟩
  rintro t ⟨k,a,w,h,_⟩
  have e := ((p k (a::w)).mp h).2
  contradiction

theorem visits (k : Nat) (w : Word) :
    Binary.parse (clock n empty true) 3 (Ruler.frame (board n empty true) (date n empty))
      k w=true ↔ k=rank n empty ∧ w=expected empty := by
  rw [←actual,unique n empty true _ _ _ (fun _ => (enough n empty).2),reached]

theorem perpetual (i : Nat) :
    let c := clock n empty false
    let y := Ruler.frame (board n empty false) (atTick n false i)
    (∃ d,Binary.Move c [2,1] y d) ∧ ∀ k,¬Binary.parse c 3 y k []=true := by
  obtain ⟨_,_,u,_,g,_⟩ := move n empty false i (by simp)
  refine ⟨⟨u,(g u).mpr rfl⟩,?_⟩
  intro k e
  exact productive n i (((unique n empty false i k [] (by simp)).mp e).2.symm)

end Rule30.Coupler.Tide

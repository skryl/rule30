import Rule30.Period20Memory

/-! A single cleared bit crosses each group of twenty sites in fifteen ticks. The proof tracks a known prefix and needs no assumptions on the rest of the eastern continuation. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def pos (k : Nat) : Int := 29+20*↑k

structure Waiting (x : Row) (f k : Nat) : Prop where
  aligned : f%5=0
  left : ∀j<pos k,x j=row f j
  first : x (pos k)=false
  second : x (pos k+1)=true

variable {x : Row} {f k : Nat}

def launch : Block := ⟨22,0x29ce73⟩

theorem eastAt (a : f%5=0) (i t k : Nat) :
    row (f+t) (pos k+↑i)=east t (29+↑i) := by
  rw [high _ _ (by unfold pos;omega)]
  dsimp only [east,pos]
  rw [show (29+20*↑k+↑i-27-2*↑(f+t : Nat) : Int)%5=(29+↑i-27-2*↑t : Int)%5 by omega]

theorem Waiting.block (h : Waiting x f (k+1)) : launch.atSite x (pos k) := by
  have g : ∀i : Fin 20,east 0 (29+↑i.val)=launch.bits.testBit i.val := by decide +kernel
  intro i hi
  change i<22 at hi
  by_cases l : i<20
  · rw [h.left _ (by unfold pos;omega)]
    exact (eastAt h.aligned i 0 k).trans (g ⟨i,l⟩)
  rcases (show i=20 ∨ i=21 by omega) with rfl|rfl
  · rw [show pos k+↑(20:Nat)=pos (k+1) by unfold pos;omega,h.first]
    rfl
  rw [show pos k+↑(21:Nat)=pos (k+1)+1 by unfold pos;omega,h.second]
  rfl

theorem quietPrefix : ∀t : Fin 15,2≤(launch.after t.val).width ∧
    ∀i : Fin 2,(launch.after t.val).bits.testBit i.val=east t.val (29+↑i.val) := by
  decide +kernel

theorem Waiting.port (h : Waiting x f (k+1)) (t i : Nat) (a : t<15) (b : i<2) :
    frame x t (pos k+↑i)=row (f+t) (pos k+↑i) := by
  obtain ⟨l,r⟩ := quietPrefix ⟨t,a⟩
  exact (Block.run h.block t i (Nat.lt_of_lt_of_le b l)).trans
    ((r ⟨i,b⟩).trans (eastAt h.aligned i t k).symm)

theorem Waiting.before (h : Waiting x f (k+1)) (t : Nat) (l : t≤15) :
    ∀j<pos k,frame x t j=row (f+t) j := by
  induction t with
  | zero =>
    intro j g
    rw [Ruler.origin,Nat.add_zero,h.left _ (by unfold pos at *;omega)]
  | succ t ih =>
    intro j g
    have a (i : Int) (z : i<pos k+2) : frame x t i=row (f+t) i := by
      by_cases b : i<pos k
      · exact ih (by omega) i b
      have r := h.port t (i-pos k).toNat (by omega) (by omega)
      rwa [show pos k+↑(i-pos k).toNat=i by omega] at r
    rw [evolve,a _ (by omega),a _ (by omega),a _ (by omega),←Nat.add_assoc,advance]

theorem Waiting.pass (h : Waiting x f (k+1)) : Waiting (frame x 15) (f+15) k := by
  have r : 2≤(launch.after 15).width ∧ (launch.after 15).bits.testBit 0=false ∧
      (launch.after 15).bits.testBit 1=true := by decide +kernel
  have a := h.aligned
  refine ⟨by omega,h.before 15 (by decide),?_,?_⟩
  · simpa using (Block.run h.block 15 0 (by omega)).trans r.2.1
  simpa using (Block.run h.block 15 1 (by omega)).trans r.2.2

theorem Waiting.arrive (h : Waiting x f k) :
    Waiting (frame x (15*k)) (f+15*k) 0 ∧
    ∀u≤15*k,∀j<29,frame x u j=row (f+u) j := by
  induction k generalizing x f with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Ruler.origin]
    refine ⟨h,?_⟩
    intro u l j a
    rw [show u=0 by omega,Ruler.origin,Nat.add_zero]
    exact h.left j a
  | succ k ih =>
    obtain ⟨g,a⟩ := ih h.pass
    constructor
    · rw [show 15*(k+1)=15+15*k by omega,Ruler.add,←Nat.add_assoc]
      exact g
    intro u l j b
    by_cases e : u≤15
    · exact h.before u e j (by unfold pos;omega)
    rw [show u=15+(u-15) by omega,Ruler.add,←Nat.add_assoc]
    exact a (u-15) (by omega) j b

end Rule30.Period20.Memory

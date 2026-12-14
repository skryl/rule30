import Rule30.Quad.WaveGate

/-! A 17-site periodic row advances twelve rays in eight ticks.
Each ray has a short alignment delay. Before any signal reaches
that ray from the right, the aligned upper interval implements
the same two-level selector. -/
namespace Rule30.Quad.Wave
open Ruler Packet Glider

def wall (j : Int) := (3166 : Nat).testBit (j%17).toNat

theorem wall_eq {a b : Int} (h : a%17=b%17) : wall a=wall b := by
  rw [wall,wall,h]

theorem wall_period (j : Int) : wall (j-17)=wall j := wall_eq (by omega)

set_option maxRecDepth 9000 in
private theorem blockCheck (i : Fin 500) :
    Mode.far.raw.testBit i.val=wall ↑i.val := by
  decide +revert +kernel

theorem block (j : Int) (a : j%17=0) : Has wall j 500 Mode.far.raw := by
  intro i hi
  exact (blockCheck ⟨i,hi⟩).trans (wall_eq (by dsimp;omega))

private theorem stepCheck (i : Fin 17) :
    (evolve Mode.far.raw 8).testBit i.val=wall (↑i.val+12) := by
  decide +revert +kernel

theorem wall_step (j : Int) : frame wall 8 j=wall (j+12) := by
  let i : Fin 17 := ⟨(j%17).toNat,by omega⟩
  have a := block (j-↑i.val) (by simp only [i];omega)
  have b := after a 8 (m:=17) (by decide) i.val i.isLt
  rw [Int.sub_add_cancel] at b
  exact b.symm.trans ((stepCheck i).trans (wall_eq (by simp only [i];omega)))

theorem wall_advance (n : Nat) (j : Int) : frame wall (8*n) j=wall (j+12*↑n) := by
  induction n generalizing j with
  | zero => simp [origin]
  | succ n ih =>
    have e : ∀ t k, frame (frame wall 8) t k=frame wall t (k+12) := by
      intro t
      induction t with
      | zero => simp only [origin];exact wall_step
      | succ t prev =>
        intro k
        rw [add,add,Courier.tick,Courier.tick,prev,prev,prev,
          show k+1+12=k+12+1 by omega,show k+2+12=k+12+2 by omega]
    rw [show 8*(n+1)=8+8*n by omega,add,e,ih,show j+12+12*↑n=j+12*↑(n+1:Nat) by omega]

def phase (j : Int) := (-10*(j+1)%17).toNat

def delay (j : Int) := 8*phase j

theorem delay_bound (j : Int) : delay j≤128 := by
  unfold delay phase;omega

theorem alignment (j : Int) : (j+1+12*↑(phase j))%17=0 := by
  have e : (j+1+12*(-10*(j+1)))%17=0 := by omega
  unfold phase
  omega

theorem aligned (j k : Int) : frame wall (delay j) k=wall (k-(j+1)) := by
  rw [delay,wall_advance]
  exact wall_eq (by have := alignment j;omega)

variable {x : Row} {j : Int} {w : Nat}

def Left (x : Row) (w : Nat) := ∀ i< -(w:Int), x i=wall i

theorem Left.local (h : Left x w) (t : Nat) (k : Int) (e : k+2*↑t< -(w:Int)) :
    frame x t k=frame wall t k :=
  light_cone (fun i _ hi => h i (by omega))

theorem Left.active (h : Left x w) (e : j+756< -(w:Int)) :
    Open (frame x (delay j)) j .far := by
  intro i hi
  change i<500 at hi
  have b := delay_bound j
  rw [h.local _ _ (by omega),aligned,show j+1+↑i-(j+1)=↑i by omega]
  exact blockCheck ⟨i,hi⟩

theorem Left.cleared (h : Left x w) (e : j+756< -(w:Int)) :
    cells (frame x (delay j)) j=⟨false,false,false,false⟩ := by
  have a := delay_bound j
  have f (m : Nat) (hm : m≤3) : frame x (delay j) (j-↑m)=false := by
    rw [h.local _ _ (by omega),aligned,show j-↑m-(j+1)= -1-↑m by omega]
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with b|b|b|b <;> rw [b] <;> decide
  have h0 := f 0 (by decide)
  have h1 := f 1 (by decide)
  have h2 := f 2 (by decide)
  have h3 := f 3 (by decide)
  simp at h0 h1 h2 h3
  rw [cells,h0,h1,h2,h3]

end Rule30.Quad.Wave

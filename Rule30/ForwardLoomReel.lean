import Rule30.HiddenTile
import Rule30.Simulation

/-! The 26-site clocks, started one tick into their cycle,
shift the contents of every port east by one slot in 442 ticks.
At the common phase each tile stores just one literal bit. -/
namespace Rule30.ForwardLoom.Reel
open HiddenTile

abbrev Labels := Int → Bool
def Free (f : Labels) :=
  (∀ j,j%17=6 → f j=true) ∧ ∀j,j%17=12 → f j=false

def now (f : Labels) (t : Nat) : Row := fun i => braid f (1+t) (i+25-↑t)
def row (f : Labels) := now f 0
def period := 442
def port (k : Int) := 442*k
def move (f : Labels) (k : Nat) : Labels := fun j => f (j-17*↑k)

variable (f : Labels) (t k : Nat) (i : Int)

theorem shifted : run (row f) t=now f t := by
  have g : ∀m j,run (row f) m j=run (braid f 0) (1+m) (j+26) := by
    intro m
    induction m with
    | zero =>
      intro j
      have u := congrFun (idle f 1) (j+25)
      rw [Ruler.frame,show j+25+↑(1:Nat)=j+26 by omega] at u
      change braid f 1 (j+25-↑(0:Nat))=run (braid f 0) 1 (j+26)
      rw [show j+25-↑(0:Nat)=j+25 by omega]
      exact u.symm
    | succ m ih =>
      intro j
      rw [run,←Nat.add_assoc,run,step,step,ih,ih,ih]
      congr 2 <;> omega
  funext j
  have h := congrFun (idle f (1+t)) (j+25-↑t)
  rw [Ruler.frame,show j+25-↑t+↑(1+t:Nat)=j+26 by omega] at h
  rw [g]
  exact h

theorem literal (j : Int) : row f (26*j)=f j := by
  rw [row,now,braid,lane,show (26*j+25-↑(0:Nat))/26=j by omega,
    show (26*j+25-↑(0:Nat))%26=25 by omega]
  cases f j <;> rfl

theorem strip (j : Int) (u : Nat) (e : u≤25) :
    row f (26*j+↑u-25)=(clock (f j) 1).testBit u := by
  rw [row,now,braid,lane,
    show (26*j+↑u-25+25-↑(0:Nat))/26=j by omega,
    show ((26*j+↑u-25+25-↑(0:Nat))%26).toNat=u by omega]

private theorem constant : ∀ x y,∀ j : Fin 25,
    (clock x 1).testBit j.val=(clock y 1).testBit j.val := by decide +kernel

theorem pattern : row f i=if i%26=0 then f (i/26) else row (fun _ => false) i := by
  split
  · have g := literal f (i/26)
    rwa [show 26*(i/26)=i by omega] at g
  rename_i a
  let j := (i+25)/26
  let u := ((i+25)%26).toNat
  have g : u<25 := by unfold u;omega
  have eq : 26*j+↑u-25=i := by unfold j u;omega
  have z := (strip f j u (by omega)).trans
    ((constant (f j) false ⟨u,g⟩).trans (strip (fun _ => false) j u (by omega)).symm)
  rwa [eq] at z

theorem fixed (g : Labels) : row f i≠row g i ↔
    i%26=0 ∧ f (i/26)≠g (i/26) := by
  rw [pattern,pattern g]
  split <;> simp_all

theorem conveyor : run (row f) (period*k)=row (move f k) := by
  funext j
  rw [shifted,row,now,now,braid,braid,lane,lane,clock,clock,move,
    show (1+period*k)%17=(1+0)%17 by unfold period;omega,
    show (j+25-↑(period*k:Nat))/26=(j+25-↑(0:Nat))/26-17*↑k by unfold period;omega,
    show (j+25-↑(period*k:Nat))%26=(j+25-↑(0:Nat))%26 by unfold period;omega]

theorem portShift : run (row f) (period*k) i=row f (i-port k) := by
  rw [shifted,row,now,now,braid,braid,lane,lane,clock,clock,
    show (1+period*k)%17=(1+0)%17 by unfold period;omega,
    show i+25-↑(period*k:Nat)=i-port k+25-↑(0:Nat) by unfold period port;omega]

theorem frozen (t : Nat) :
    run (row f) (t+period*k) i=run (row f) t (i-port k) := by
  rw [shifted,shifted,now,now,braid,braid,lane,lane,clock,clock,
    show (1+(t+period*k))%17=(1+t)%17 by unfold period;omega,
    show i+25-↑(t+period*k:Nat)=i-port k+25-↑t by unfold period port;omega]

theorem Free.move {f : Labels} (h : Free f) : Free (Reel.move f k) :=
  ⟨fun j l => h.1 _ (by omega),fun j l => h.2 _ (by omega)⟩

end Rule30.ForwardLoom.Reel

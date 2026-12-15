import Rule30.ForwardLoomWeaveScore

/-! Repeated cold weighing blocks give a doubly periodic background.
A translation by 1,401 sites changes the phase by 7. Each stationary
site has an exact 1,401-tick clock. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave Weave.Block
open Ruler (frame)

def stock (j : Int) (p : Nat) : Row := fun i =>
  let r := (i-j)%1401
  (field weigh ((↑p+i-j-r-27)%34).toNat).testBit r.toNat

theorem same_stock {j k : Int} {p q : Nat}
    (u : j%1401=k%1401) (v : (↑p-j)%34=(↑q-k)%34) :
    stock j p=stock k q := by
  funext i
  unfold stock
  rw [show (i-j)%1401=(i-k)%1401 by omega]
  dsimp only
  rw [show (↑p+i-j-(i-k)%1401-27)%34=(↑q+i-k-(i-k)%1401-27)%34 by omega]

theorem lateral (j : Int) (p : Nat) (i : Int) :
    stock j p (i+47634)=stock j p i := by
  unfold stock
  rw [show (i+47634-j)%1401=(i-j)%1401 by omega]
  dsimp only
  rw [show (↑p+(i+47634)-j-(i-j)%1401-27)%34=(↑p+i-j-(i-j)%1401-27)%34 by omega]

theorem under (j : Int) (p : Nat) :
    Strip (stock j p) (j-1401) 1401 (field weigh p) := by
  intro i hi
  rw [stock,show (j-1401+↑i-j)%1401=↑i by omega]
  rw [show (↑i:Int).toNat=i by omega,field,
    show ((↑p+(j-1401+↑i)-j-↑i-27)%34).toNat%34=p%34 by omega]
  rfl

theorem pair_stock (j : Int) (p : Nat) :
    Strip (stock j p) j 2 (pair p) := by
  rw [same_stock (k:=j+1401) (q:=p+7) (by omega) (by omega)]
  have z := foot (b:=weigh) (under (j+1401) (p+7))
  rw [show j+1401-1401=j by omega,show skew weigh=27 by rfl,pair,
    show (p+7+27)%34=p%34 by omega] at z
  exact z

theorem shift_stock (j : Int) (p : Nat) :
    frame (stock j p) 1=stock j (p+1) := by
  funext i
  let k := i-(i-j)%1401+1401
  let q := ((↑p-j+k)%34).toNat
  have f : j%1401=k%1401 := by unfold k; omega
  have g : (↑p-j)%34=(↑q-k)%34 := by unfold q; omega
  rw [same_stock f g,same_stock (p:=p+1) (q:=q+1) f (by omega)]
  have z := Pace.join (l:=span weigh) (under k q) (pair_stock k q) (field_step weigh q).1
  have y : Strip (frame (stock k q) 0) (k-↑(span weigh)) (span weigh+2)
      (2^(span weigh)*pair q+field weigh q) := by rw [Ruler.origin]; exact z
  have a := y.next.trim (by omega) (field_step weigh q).2.2
  have e : k-1401+↑((i-j)%1401).toNat=i := by unfold k; omega
  have d := (a ((i-j)%1401).toNat (by change _<1401; omega)).trans
    (under k (q+1) ((i-j)%1401).toNat (by omega)).symm
  rw [show k-↑(span weigh)=k-1401 by rfl,e] at d
  exact d

theorem run_stock (j : Int) (p t : Nat) :
    frame (stock j p) t=stock j (p+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero]
  | succ t ih => rw [Ruler.add,ih,shift_stock,Nat.add_assoc]

def Beat (t : Nat) := stock 90 (92+t) (-↑t)

theorem beat_period (t : Nat) : Beat (t+1401)=Beat t := by
  unfold Beat stock
  simp only
  rw [show (-↑(t+1401)-90)%1401=(-↑t-90)%1401 by omega]
  rw [show (↑(92+(t+1401))+ -↑(t+1401)-90-(-↑t-90)%1401-27)%34=
    (↑(92+t)+ -↑t-90-(-↑t-90)%1401-27)%34 by omega]

def Low (x : Row) (j : Int) (p : Nat) := ∀ i<j, x i=stock j p i

variable {x : Row} {j : Int} {p : Nat}

theorem Low.block (h : Low x j p) : Strip x (j-1401) 1401 (field weigh p) := by
  intro i hi
  exact (h _ (by omega)).trans (under j p i hi)

theorem Low.down (h : Low x j p) : Low x (j-1401) (p+27) := by
  intro i hi
  rw [h _ (by omega),same_stock (k:=j-1401) (q:=p+27) (by omega) (by omega)]

theorem Low.adjust (h : Low x j p) {q : Nat} (e : p%34=q%34) : Low x j q := by
  unfold Low
  rw [same_stock (j:=j) (k:=j) (q:=p) rfl (by omega)]
  exact h

theorem Low.wait (h : Low x j p) {t : Nat}
    (w : ∀ r, r<t → Strip (frame x r) j 2 (pair (p+r))) :
    Low (frame x t) j (p+t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    have g := ih fun r hr => w r (by omega)
    have e (i : Int) (u : i<j+2) : frame x t i=frame (stock j p) t i := by
      rw [run_stock]
      by_cases v : i<j
      · exact g i v
      have z := (w t (by omega) (i-j).toNat (by omega)).trans
        (pair_stock j (p+t) (i-j).toNat (by omega)).symm
      rw [show j+↑(i-j).toNat=i by omega] at z
      exact z
    intro i hi
    rw [←run_stock,advance,advance,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem east {x : Row} {j : Int} {p : Nat}
    (h : ∀ i≥j, x i=stock j p i) (t : Nat) :
    Strip (frame x t) j 2 (pair (p+t)) := by
  intro r hr
  rw [Ruler.same h t _ (by omega),run_stock,pair_stock j (p+t) r hr]

end Rule30.ForwardLoom.Drum

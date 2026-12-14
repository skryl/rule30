import Rule30.TransitPostLoad
import Rule30.Toffoli

/-!
The packet supplies more than its first two observations. If the
payload in cell 15 is low, cell 17 must be high after a delay of at
least four. At even arrivals a longer message can supply an independent
bit in cell 16 instead.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open West.Wait (Message)
open Center (Edge)

variable {x : Row} {n t : Nat} {a : Int} {b : Bool}

theorem twice (x : Row) (t : Nat) (j : Int) :
    frame x (t+2) j=(frame x t j ^^ ((frame x t (j+1) == frame x t (j+2)) &&
      (frame x t (j+3) || frame x t (j+4)))) := by
  rw [Ruler.add]
  exact Toffoli.twice _ _

private theorem left (x : Row) (t : Nat) (j : Int) :
    Carrier.ray x (t+2) j =
      (Carrier.ray x t (j-4) ^^ ((Carrier.ray x t (j-3) == Carrier.ray x t (j-2)) &&
        (Carrier.ray x t (j-1) || Carrier.ray x t j))) := by
  have q := Toffoli.twice (Carrier.ray x t) (j-4)
  rw [Carrier.add,Carrier.ray,show j-4+2=j-↑(2:Nat) by omega,
    show j-4+1=j-3 by omega,show j-4+3=j-1 by omega,show j-4+4=j by omega] at *
  exact q

private theorem edge_ray (h : Edge x a) (t : Nat) : Edge (Carrier.ray x t) a :=
  ⟨(h.after t).1,fun j l => (h.after t).2 _ (by omega)⟩

private theorem one (h : Edge x a) (t : Nat) : Carrier.ray x (t+1) (a+1)=true := by
  rw [Carrier.advance,show a+1-1=a by omega,(edge_ray h t).1,(edge_ray h t).2 _ (by omega)]
  simp [localRule]

private theorem two (h : Edge x a) (t : Nat) : Carrier.ray x (t+2) (a+2)=false := by
  rw [left,show a+2-2=a by omega,(edge_ray h t).1,(edge_ray h t).2 _ (by omega),
    (edge_ray h t).2 _ (by omega)]
  simp

private theorem three (h : Edge x a) (t : Nat) :
    Carrier.ray x (2*(t+1)) (a+3)=(x (a+1) && (x (a+2) || x (a+3))) := by
  induction t with
  | zero =>
    rw [show 2*(0+1)=0+2 by decide,left]
    simp only [Carrier.ray,run,Int.ofNat_zero,Int.sub_zero]
    rw [h.2 _ (by omega),show a+3-3=a by omega,h.1,
      show a+3-2=a+1 by omega,show a+3-1=a+2 by omega]
    simp
  | succ t ih =>
    rw [show 2*(t+1+1)=2*(t+1)+2 by omega,left]
    have z : Carrier.ray x (2*(t+1)) (a+2)=false := two h (2*t)
    have y : Carrier.ray x (2*(t+1)) (a+1)=true := by
      rw [show 2*(t+1)=2*t+1+1 by omega,one h]
    rw [(edge_ray h _).2 _ (by omega),show a+3-3=a by omega,(edge_ray h _).1,
      show a+3-2=a+1 by omega,y,show a+3-1=a+2 by omega,z,ih]
    simp

private theorem four (h : Edge x a) (t : Nat) : Carrier.ray x (t+4) (a+4)=true := by
  rw [show t+4=t+2+2 by omega,left,show a+4-4=a by omega,(edge_ray h _).1,
    show a+4-3=a+1 by omega,one h (t+1),show a+4-2=a+2 by omega,two h]
  rfl

private def crop (x : Row) : Row := fun j => if j≤14 then false else x j

private theorem leading (m : Message x n false) : Edge (crop x) (13+2*n) := by
  have := m.delay
  constructor
  · rw [crop,if_neg (by omega),m.bit];rfl
  intro j lo
  rw [crop]
  split
  · rfl
  exact m.gap _ (by omega) lo

private theorem expose (x : Row) (n : Nat) (j : Int) (l : 14<j) :
    frame x n j=Carrier.ray (crop x) n (j+2*n) := by
  rw [Carrier.ray,frame,show j+2*n-↑n=j+↑n by omega]
  apply light_cone
  intro i lo _
  rw [crop,if_neg (by omega)]

theorem extra (m : Message x n false) (le : 4≤n) : frame x n 17=true := by
  have p := four (leading m) (n-4)
  rw [Nat.sub_add_cancel le] at p
  rw [expose _ _ _ (by decide),show (17:Int)+2*n=13+2*n+4 by omega,p]

private theorem leading_one (m : Message x n true) : Edge (crop x) (14+2*n) := by
  have h := m.delay
  constructor
  · have u : x (13+2*n)=false := m.bit
    have v := m.live
    rw [u,Bool.false_or] at v
    rw [crop,if_neg (by omega)]
    exact v
  intro j lo
  rw [crop]
  split
  · rfl
  by_cases l : j<13+2*n
  · exact m.gap _ (by omega) l
  rw [show j=13+2*n by omega]
  exact m.bit

theorem outer (m : Message x n true) (even : n%2=0) :
    frame x n 17=(x (15+2*n) && (x (16+2*n) || x (17+2*n))) := by
  have := m.delay
  have p := three (leading_one m) (n/2-1)
  rw [show 2*(n/2-1+1)=n by omega,
    show (14:Int)+2*n+1=15+2*n by omega,
    show (14:Int)+2*n+2=16+2*n by omega,
    show (14:Int)+2*n+3=17+2*n by omega] at p
  rw [expose _ _ _ (by decide),p,crop,crop,crop,if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

theorem low_neighbor (m : Message x n true) : frame x n 16=false := by
  have h := m.delay
  have lead := leading_one m
  have p := two lead (n-2)
  rw [Nat.sub_add_cancel h] at p
  rw [expose _ _ _ (by decide),show (16:Int)+2*n=14+2*n+2 by omega,p]

theorem command (m : Message x n b) (le : 4≤n) :
    b=false → (frame x n 16 || frame x n 17)=true := by
  intro e
  subst b
  rw [extra m le,Bool.or_true]

theorem alternative (m : Message x n false) (even : n%2=0) :
    frame x n 16=(x (14+2*n) && (x (15+2*n) || x (16+2*n))) := by
  have := m.delay
  have p := three (leading m) (n/2-1)
  rw [show 2*(n/2-1+1)=n by omega,
    show (13:Int)+2*n+1=14+2*n by omega,
    show (13:Int)+2*n+2=15+2*n by omega,
    show (13:Int)+2*n+3=16+2*n by omega] at p
  rw [expose _ _ _ (by decide),p,crop,crop,crop,if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

end Rule30.Transit.Post

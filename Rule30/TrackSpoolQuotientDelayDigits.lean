import Rule30.TrackSpoolQuotientDelayDial

/-!
On arrival, four single cells give the low four bits of an arbitrary
delay in units of 3060 ticks. The initial patch depends on the common
earliest arrival time A, never on the delayed value. The result
requires no simulation of the intervening ticks by a reader.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Digits
open HiddenTile HiddenFollow.Phase
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def offset (A : Nat) := (1088-A%1088)%1088
def install (z : Row) (j : Int) (A : Nat) : Row := fun i =>
  if j-12≤i ∧ i<j then (clock (offset A)).testBit (i-(j-12)).toNat else z i

variable {x z : Row} {j : Int} {p a t d A : Nat}

theorem parts (r : Nat) : clock r<4096 ∧ ∀q : Fin 4,eff q.val=pair (18+r) →
    tick (4096*q.val+clock r)%4096=clock (r+1) := by
  have h := tour ⟨r/34%32,by omega⟩ ⟨r%34,by omega⟩
  change clock (34*(r/34%32)+r%34)<4096 ∧ _ at h
  dsimp only at h
  simp only [clock,pair] at h ⊢
  rw [show (34*(r/34%32)+r%34)/34%32=r/34%32 by omega,
    show (34*(r/34%32)+r%34)%34=r%34 by omega,
    show (18+(34*(r/34%32)+r%34))%34=(18+r)%34 by omega,
    show (34*(r/34%32)+r%34+1)/34%32=(r+1)/34%32 by omega,
    show (34*(r/34%32)+r%34+1)%34=(r+1)%34 by omega] at h
  exact h

theorem along (e : (18+a)%34=p%34)
    (w : Strip x (j-12) 12 (clock a))
    (g : ∀r<t,Border (frame x r) j (p+r)) :
    Strip (frame x t) (j-12) 12 (clock (a+t)) := by
  induction t with
  | zero => rwa [Ruler.origin]
  | succ t ih =>
    obtain ⟨q,y,v⟩ := (g t (by omega)).small
    have c := ih (fun i l => g i (by omega))
    have z := Pace.join (l:=12) c y (parts (a+t)).1
    have u : pair (p+t)=pair (18+(a+t)) := by
      rw [pair,pair,show (p+t)%34=(18+(a+t))%34 by omega]
    rw [←Nat.add_assoc]
    exact z.next.trim (Nat.le_refl _) ((parts (a+t)).2 q (v.trans u))

theorem aligned (d A : Nat) : clock (offset A+(A+3060*d))=table d := by
  unfold offset clock table
  rw [show ((1088-A%1088)%1088+(A+3060*d))/34%32=(90*d)%32 by omega,
    show ((1088-A%1088)%1088+(A+3060*d))%34=0 by omega,layer,stamp,stamp,Nat.mod_mod]

theorem read (h : Bridge.Arrival x j 24 .low (A+3060*d))
    (e : ∀i,i<j → x i=install z j A i) :
    Strip (frame x (A+3060*d)) (j-12) 12 (table d) := by
  have g := h.2.2
  change (24+(A+3060*d))%34=18 at g
  rw [←aligned d A]
  refine along (p:=24) (by unfold offset;omega) ?_ h.1
  intro i hi
  rw [e _ (by omega),install,if_pos (by omega),show (j-12+↑i-(j-12)).toNat=i by omega]

theorem raw (h : Strip (frame x t) (j-12) 12 (table d)) :
    frame x t (j-6)=d.testBit 0 ∧ frame x t (j-8)=d.testBit 1 ∧
    frame x t (j-9)=d.testBit 2 ∧ frame x t (j-12)=d.testBit 3 := by
  have b := bits ⟨d%16,by omega⟩
  have z (i : Nat) (l : i<4) : (d%16).testBit i=d.testBit i := by
    change (d%2^4).testBit i=_
    rw [Nat.testBit_mod_two_pow];simp [l]
  have u : table (d%16)=table d := by
    rw [table,table,stamp,stamp,show 90*(d%16)%32=90*d%32 by omega]
  dsimp only at b
  rw [u,z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide)] at b
  refine ⟨?_,?_,?_,?_⟩
  · rw [show j-6=j-12+↑(6:Nat) by omega];exact (h 6 (by decide)).trans b.1
  · rw [show j-8=j-12+↑(4:Nat) by omega];exact (h 4 (by decide)).trans b.2.1
  · rw [show j-9=j-12+↑(3:Nat) by omega];exact (h 3 (by decide)).trans b.2.2.1
  · simpa using (h 0 (by decide)).trans b.2.2.2

end Rule30.TrackSpool.Quotient.Delay.Digits

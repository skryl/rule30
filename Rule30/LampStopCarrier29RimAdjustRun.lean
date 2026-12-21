import Rule30.LampStopCarrier29RimAdjust
import Rule30.LampStopCarrier29RimOutput

/-! Arbitrary incoming quotients. The low bit participates in both the carry
and the new raw bit. The same computation accepts an open continuation. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust
open Field.Crystal (film Piece)
open Rearm (Machine West)

variable {x : Row} {n k q m w : Nat} {u v : Trace} {s : RingScan.Tape} {d b : Bool}

def high (d : Bool) (k : Nat) := k/2+(d && odd k).toNat
def low (d : Bool) (k : Nat) := !d && odd k
def result (d : Bool) (k : Nat) := 2*high d k+(low d k).toNat

theorem represented (d : Bool) (k : Nat) : result d k=k+(d && odd k).toNat := by
  unfold result high low odd
  by_cases h : k%2=1
  · cases d <;> simp [h] <;> omega
  cases d <;> simp [h] <;> omega

def mount (d : Bool) (s : RingScan.Tape) :=
  Rec.concat amplifier.testBit 5005 (Rec.concat (plate d).testBit 2784 s)

theorem turns (f : Nat → Carry) (c : ∀j,f (58+j)=f j)
    (e : u.reverse=(List.range 58).map f) (r : Nat) (v : Trace) :
    film u r ((List.range q).map f ++ v)=(List.range (58*r+q)).map f ++ v := by
  induction r with
  | zero => simp [film,Twin.train]
  | succ r ih =>
    rw [Nat.add_comm r,←Field.Crystal.film_more,ih,film,
        show (Twin.train u [] 1).reverse=u.reverse by simp [Twin.train],e,
        show 58*(1+r)+q=58+(58*r+q) by omega,List.range_add (n:=58),List.map_append,
        List.map_map,show f ∘ (58+·)=f by funext i;exact c i,List.append_assoc]

theorem input : film source (k/2) (start (odd k))=Rearm.signal k := by
  have z : start (odd k)=(List.range (29*(k%2))).map clock ++ pulse := by
    unfold start odd
    by_cases e : k%2=1
    · rw [e,decide_eq_true rfl,if_pos rfl];decide
    rw [decide_eq_false e,if_neg (by decide),show k%2=0 by omega];rfl
  rw [z,turns clock (fun j => clock_congr (by omega)) (by decide),
    show 58*(k/2)+29*(k%2)=29*k by omega,Rearm.signal,Rearm.carrier,
    show (fun r : Nat => clock (0+r))=clock by funext i;rw [Nat.zero_add]]

theorem output (d : Bool) (k : Nat) :
    film terminal (k/2+58+(37+(d && odd k).toNat)) (finish d (odd k))=
      march 1 (5567+58*high d k) ++ burst (low d k) := by
  unfold finish march low high
  rw [turns (fun j => mode (1+j)) (fun j => mode_congr (by omega)) (by decide),
    show 58*(k/2+58+(37+(d && odd k).toNat))+57=5567+58*(k/2+(d && odd k).toNat) by omega]

theorem feed (a : Arrival x n 0 (29*k)) :
    Shows x n (film source (k/2) (start (odd k))) := by
  rw [input,Rearm.signal,Rearm.carrier]
  intro i l
  by_cases z : i<29*k
  · rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range]
    exact a.prior _ z
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 29*k≤i)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left]
  exact a.active _ (by simp at l;omega)

theorem segment (l : 2≤n) (a : Shows x n u)
    (h : West x n=Rec.concat w.testBit m s) (g : Piece u v m w) :
    Shows x (n+m) v ∧ West x (n+m)=s := by
  let r := 12+2*u.length+2*v.length
  have f := Lane.view x r
  have b := (f.history (u:=u) l (by unfold r;omega)).mpr a
  have o := g (n:=r+n) (by omega) b (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega]
    change West x n j=w.testBit j
    rw [h,Rec.concat,if_pos hj])
  rw [Nat.add_assoc] at o
  refine ⟨(f.history (by omega) (by unfold r;omega)).mp o,?_⟩
  rw [show West x (n+m)=drop (West x n) m by
    funext j;simp [West,drop,Nat.add_assoc],h,Rec.tail]

theorem emit (a : Machine x n k (mount d s))
    (p : Piece (film source (k/2) (start (odd k)))
      (film bridge (k/2+58) (boosted (odd k))) 5005 amplifier)
    (r : Piece (film bridge (k/2+58) (boosted (odd k)))
      (film terminal (k/2+58+(37+(d && odd k).toNat)) (finish d (odd k))) 2784 (plate d)) :
    Edge x (n+7789) 1 (5567+58*high d k) (burst (low d k)) ∧ West x (n+7789)=s := by
  have l := a.space
  obtain ⟨a₁,e₁⟩ := segment l (feed a.live) a.west p
  obtain ⟨a₂,e₂⟩ := segment (by omega) a₁ e₁ r
  rw [Nat.add_assoc] at a₂ e₂
  rw [output] at a₂
  rw [←Ruler.origin x] at a₂
  refine ⟨?_,e₂⟩
  have g := rise (p:=1) (t:=0) (fun _ h => by omega) rfl (by omega) a₂
  rwa [Nat.zero_add] at g

end Adjust
end Rule30.LampStop.Carrier29.Rim

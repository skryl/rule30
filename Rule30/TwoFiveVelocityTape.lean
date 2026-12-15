import Rule30.TwoFiveVelocity

/-! After the velocity choice one full Compass observation suffices
to hand the physical count to an independently chosen Compass tape. -/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (shift)
open Rotor.Front.Pair (Program)
open Rotor.Front.Pair.Compass
open Routing.Op (LeftEq)
open Ruler (frame)

def below (m : Nat) (y : Row) := FromRay.install (stock 0) ((-940:Int)*m) (820*m) y
def feed (m : Nat) (y : Row) := load (fun j => below m y (j-13))
def replace (x : Row) : Row := fun j => if j<0 then arm j else x j

variable {x y : Row} {m : Nat}

theorem commonUpper (l : LeftEq x (feed m y)) (g : x 1=true) :
    ∀ i≥ (-940:Int)*m, head x i=head (replace x) i := by
  have l' : LeftEq (replace x) arm := fun _ hi => if_pos hi
  have g' : replace x 1=true := (if_neg (by decide : ¬(1:Int)<0)).trans g
  intro i hi
  by_cases small : i< -13
  · have eq := (prepare l g).2 i small
    have e := (prepare l' g').2 i small
    rw [eq,e,Int.add_sub_cancel,below,FromRay.high _ _ _ _ _ hi]
  rw [head,head,shift,shift]
  apply light_cone
  intro j lo top
  by_cases high : j<0
  · rw [l j high,l' j high,feed,arm,load,load,FromRay.high _ _ _ _ _ (by omega),
      FromRay.high _ _ _ _ _ (by omega)]
  exact (if_neg high).symm

private theorem shadow (pos : 0<m) (l : LeftEq x (feed m y)) (g : x 1=true) :
    Record (magnitude (x 0) m) (checkpoint (head x) m) ∧
    ∀ t<820*m, ∀ i, (-940:Int)*m≤i → i< (-940:Int)*m+2 → frame (head x) t i=stock (0+t) i := by
  have l' : LeftEq (replace x) arm := fun _ hi => if_pos hi
  have g' : replace x 1=true := (if_neg (by decide : ¬(1:Int)<0)).trans g
  have r := lanes l' g'
  rw [show replace x 0=x 0 by simp [replace]] at r
  have a := read r pos
  constructor
  · apply a.copy
    intro i hi
    exact Ruler.same (commonUpper l g) _ _ (by omega)
  have b : Clean (head (replace x)) 0 (820*m) ((-940:Int)*m) := (move r pos).2
  intro t ht i lo hi
  exact (Ruler.same (commonUpper l g) _ _ (by omega)).trans (b t ht i hi)

theorem route (pos : 0<m) (l : LeftEq x (feed m y)) (g : x 1=true) :
    Record (magnitude (x 0) m) (checkpoint (head x) m) ∧ LeftEq (checkpoint (head x) m) y := by
  obtain ⟨a,b⟩ := shadow pos l g
  refine ⟨a,?_⟩
  have high (i : Int) (hi : (-940:Int)*m≤i) : below m y i=stock 0 i :=
    FromRay.high _ _ _ _ _ hi
  have eq (t : Nat) (ht : t≤820*m) (i : Int) (hi : i< (-940:Int)*m) :
      frame (head x) t i=frame (below m y) t i := by
    induction t generalizing i with
    | zero =>
      rw [Ruler.origin,Ruler.origin,(prepare l g).2 i (by omega),Int.add_sub_cancel]
    | succ t ih =>
      have near (j : Int) (hj : j< (-940:Int)*m+2) : frame (head x) t j=frame (below m y) t j := by
        by_cases low : j< (-940:Int)*m
        · exact ih (by omega) j low
        rw [b t (by omega) j (by omega) hj,Ruler.same high _ _ (by omega),DoubleTape.phase]
      rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,near i (by omega),
        near (i+1) (by omega),near (i+2) (by omega)]
  intro i hi
  change frame (head x) (820*m) (i+ (-940:Int)*m)=y i
  rw [eq (820*m) (by omega) _ (by omega),below,FromRay.low _ _ _ _ _ (by omega),
    show i+ (-940:Int)*m- (-940:Int)*m=i by omega]

def link (p : Program) := feed 1 (Rotor.Front.Pair.Compass.seed p 0)

theorem active {p : Program} (l : LeftEq x (link p)) (g : x 1=true) (m : Nat) :
    Active p m (Rotor.Front.Pair.Compass.count p (x 0).toNat m) (checkpoint (head x) (m+1)) := by
  obtain ⟨r,u⟩ := route (m:=1) (by decide) l g
  rw [show magnitude (x 0) 1=(x 0).toNat by cases x 0 <;> decide] at r
  have a : Active p 0 (x 0).toNat (checkpoint (head x) 1) := by
    refine ⟨r,?_⟩
    intro i
    rw [u _ (by omega)]
    exact (initial p 0).2 _
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [Rotor.Front.Pair.Compass.count,checkpoint.next]
    exact ih.next

def world (p : Program) := wire (link p)

theorem carry (p : Program) (q : Bool) (m : Nat) :
    Active p m (Rotor.Front.Pair.Compass.count p q.toNat m) (checkpoint (head (world p q)) (m+1)) := by
  obtain ⟨l,e,g⟩ := wire.ready (link p) q
  have a := active l g m
  rwa [e] at a

end Rule30.Two.Feedback.Five.Velocity

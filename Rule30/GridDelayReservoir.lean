import Rule30.GridDelayTape
import Rule30.TransitFrontRegister

/-!
A reference for the waiting phase. Its entire eastern half consists of
periodic Drift laps, so the five receiver cells return in 136 ticks.
A single further one and a blank western half create arbitrarily many
new carry rays. The addresses depend only on the five-cell literal.
-/
namespace Rule30.Grid.DelayWord.Reservoir
open ForwardLoom ForwardLoom.Weave
open HiddenTile (Strip)
open Ruler (frame)
open Increment (Digit raw)
open Transit.Front (Rays)

theorem translate (x : Row) (r : Int) (t : Nat) (i : Int) :
    frame (atCut x r) t i=frame x t (r+i) := by
  rw [frame,shifted,frame,Int.add_assoc]

theorem equal {x y : Row} {bs : List Block} {p : Nat} {r : Int}
    (g : Cold x r p bs) (h : Cold y r p bs) (i : Int)
    (l : r-↑(width bs)≤i) (u : i<r) : x i=y i := by
  induction bs generalizing p r with
  | nil => rw [width] at l;omega
  | cons b bs ih =>
    rw [Cold] at g h
    rw [width] at l
    by_cases a : r-↑(span b)≤i
    · have q := g.1 (i-(r-↑(span b))).toNat (by omega)
      have z := h.1 (i-(r-↑(span b))).toNat (by omega)
      rw [show r-↑(span b)+↑(i-(r-↑(span b))).toNat=i by omega] at q z
      exact q.trans z.symm
    exact ih g.2 h.2 (by omega) (by omega)

theorem idle (t : Nat) : Strip (frame Drift.west t) 0 2 (pair (17+t)) := by
  let k := t+1
  have p : t<Drift.arrival [] k := by
    rw [(Drift.forward [] rfl k).2]
    unfold k;omega
  intro i h
  have a := Drift.idle_pair [] k t p i h
  rw [←translate] at a
  rw [Int.zero_add,←a,frame,frame]
  apply light_cone
  intro j _ l
  unfold atCut
  rw [(Drift.exterior [] _).1 (by unfold Drift.ray k;omega)]
  unfold Drift.west Drift.ray
  rw [show (-1-(-49104*↑k+j))%49104=(-1-j)%49104 by omega]

theorem shift (u v : Int) (e : u%49104=v%49104) (t : Nat) :
    frame Drift.west t u=frame Drift.west t v := by
  have h : atCut Drift.west u=atCut Drift.west v := by
    funext i
    unfold atCut Drift.west
    rw [show (-1-(u+i))%49104=(-1-(v+i))%49104 by omega]
  simpa only [translate,Int.add_zero] using congrArg (fun y => frame y t 0) h

theorem restores : frame Drift.west 34=Drift.west := by
  have c : Cold Drift.west 0 17 (program Drift.lap) := by
    have u := Drift.stripe [] 0
    rw [Int.natCast_zero,Int.mul_zero] at u
    exact Scale.congruent u (fun i _ h => (Drift.exterior [] i).1 h)
  have v := (c.wait (t:=34) fun i _ => idle i).adjust (q:=17) (by decide)
  funext j
  let q := j%49104-49104
  have e : j%49104=q%49104 := by unfold q;omega
  rw [shift _ _ e 34,equal v c q (by rw [(Drift.cycle false).2.2.1];unfold q;omega)
    (by unfold q;omega)]
  simpa only [Ruler.origin] using (shift _ _ e 0).symm

theorem cycles (n : Nat) : frame Drift.west (34*n)=Drift.west := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih => rw [Nat.mul_succ,Ruler.add,ih,restores]

def seed : Row := fun i => if i<0 then decide (i= -6) else Drift.west i
def ref (a : Digit) := Receiver.place seed 0 5 (raw a)

theorem edge (a : Digit) : Center.Edge (ref a) (-6) := by
  constructor
  · rw [ref,Receiver.outside _ _ _ _ _ (by omega),seed,if_pos (by decide)];rfl
  intro i h
  rw [ref,Receiver.outside _ _ _ _ _ (by omega),seed,if_pos (by omega)]
  exact decide_eq_false (by omega)

theorem above (t : Nat) (j : Int) (l : 0≤j) :
    frame seed t j=frame Drift.west t j :=
  Ruler.same (a:=0) (fun i h => by rw [seed,if_neg (by omega)]) t j l

theorem pair_at (a : Digit) (t : Nat) : Strip (frame (ref a) t) 0 2 (pair (17+t)) := by
  intro i h
  rw [ref,Receiver.same _ _ _ _ _ _ (by omega),above _ _ (by omega)]
  exact idle t i h

theorem restored (a : Digit) (i : Int) (l : -5≤i) :
    frame (ref a) 136 i=ref a i := by
  by_cases j : 0≤i
  · rw [ref,Receiver.same _ _ _ _ _ _ j,above _ _ j,show 136=34*4 from rfl,cycles,
      Receiver.outside _ _ _ _ _ (.inr j),seed,if_neg (by omega)]
  have p : ∀ t<136, Strip (frame seed t) 0 2 (pair (17+t)) := by
    intro t _ n h
    rw [above _ _ (by omega)]
    exact idle t n h
  have z := Receiver.waiting_pair p (Increment.period a).1 136 (by decide)
    (i+5).toNat (by omega)
  rw [show (0:Int)-↑(5:Nat)+↑(i+5).toNat=i by omega,(Increment.period a).2] at z
  rw [ref, z]
  unfold Receiver.place
  rw [if_pos (by omega),show i-(0-↑(5:Nat))=i+5 by omega]

def spacing (j : Nat) := 136*2^j

theorem reset (a : Digit) (j : Nat) :
    ∀ i≥-5,frame (ref a) (spacing j) i=ref a i := by
  induction j with
  | zero => exact restored a
  | succ j ih =>
    rw [show spacing (j+1)=spacing j+spacing j by
      unfold spacing;rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two],Ruler.add]
    intro i h
    exact (Ruler.same ih _ _ h).trans (ih i h)

def change (a : Digit) (j d : Nat) :=
  decide (frame (ref a) (spacing j) (-6-↑d)≠ref a (-6-↑d))

def depth (a : Digit) (j : Nat) := Odometer.first (change a j) (2*spacing j)
def tap (a : Digit) (j : Nat) : Int := -6-↑(depth a j)

theorem endChange (a : Digit) (j : Nat) : change a j (2*spacing j)=true := by
  have p : 0<spacing j := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  rw [change,frame,show -6-↑(2*spacing j:Nat)+↑(spacing j)= -6-↑(spacing j) by omega,
    ((edge a).after _).1,(edge a).2 _ (by omega)]
  rfl

theorem rays (a : Digit) : Rays (ref a) 136 (tap a) := by
  intro j
  obtain ⟨_,prev,last⟩ := Odometer.first_spec (change a j) (2*spacing j)
  have p : change a j (depth a j)=true := by
    cases e : change a j (depth a j)
    · rw [←e,show depth a j=2*spacing j from last e]
      exact endChange a j
    rfl
  refine ⟨of_decide_eq_true p,?_⟩
  intro i h
  by_cases l : -5≤i
  · exact reset a j i l
  have u : change a j (-6-i).toNat=false := prev _ (by unfold tap depth at h;omega)
  rw [change,show -6-↑(-6-i).toNat=i by omega,decide_eq_false_iff_not,Decidable.not_not] at u
  exact u

theorem bounds (a : Digit) (j : Nat) :
    -6-2*↑(spacing j)≤tap a j ∧ tap a j≤-6-↑j := by
  have b : depth a j≤2*spacing j := (Odometer.first_spec ..).1
  have p := (rays a).upper j
  unfold tap at *
  omega

end Rule30.Grid.DelayWord.Reservoir

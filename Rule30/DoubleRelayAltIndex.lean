import Rule30.DoubleRelayAltAmount

/-!
The single timing marker and the original packet have distinct right
fronts until after the decision. Their separation is unchanged by any
edits to their west, including the reversed increment experiments.
-/
namespace Rule30.Two.RelayTrack
open Recurrent Recurrent.Line
open Choice (board center)
open Choice.Index (put tag last lastBit last_eq)
open Double (Edge)

def Matches (mask : Mask) (x y : Nat) (g : Bool) (t : Nat) (z : Row) :=
  ∀ i : Int, 6*↑(extent mask x y)+99+t≤i → z i=run (install mask x y g) t i

variable {mask : Mask} {x y t b : Nat} {g : Bool} {z : Row}

theorem Matches.advance (a : Matches mask x y g t z) (u : Nat) :
    Matches mask x y g (t+u) (Rule30.run z u) := by
  intro i l
  rw [run_add]
  apply light_cone
  intro j h _
  exact a j (by omega)

theorem Matches.changed (a : Matches mask x y g t z) (i : Int)
    (l : i<6*↑(extent mask x y)+99+t) : Matches mask x y g t (toggle z i) := by
  intro j h
  rw [toggle,if_neg (by omega),a _ h]

private theorem front {z : Row} {r : Int} (h : Edge z r) (t : Nat) :
    Edge (run z t) (r+t) := by
  have f : Rightmost z (fun _ => false) r := ⟨by rw [h.1];exact Bool.noConfusion,h.2⟩
  have p : run (fun _ => false) t=(fun _ => false) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  have q := f.after t
  rw [p] at q
  exact ⟨(by have u : run z t (r+t)≠false := q.1;simpa using u),q.2⟩

private def base (mask : Mask) (x y : Nat) (g : Bool) := board (raw mask x y g) (max x y) (padding mask x y)

private theorem original (mask : Mask) (x y : Nat) (g : Bool) :
    Edge (base mask x y g) (6*↑(extent mask x y)+lastBit g) := by
  have h (i : Int) (p : 0≤i) (u : i<102) :
      base mask x y g (6*↑(extent mask x y)+i)=(word (signal g)).testBit i.toNat := by
    change raw mask x y g (6*↑(extent mask x y)+i-6*↑(extent mask x y))=_
    rw [show (6: Int)*↑(extent mask x y)+i-6*↑(extent mask x y)=i by omega,
      raw,Feedback.seed,if_neg (by omega),if_pos u,Feedback.packet,Bool.not_not]
  constructor
  · rw [h _ (by unfold lastBit;split <;> omega) (by unfold lastBit;split <;> omega)]
    cases g <;> decide
  intro j hj
  let i := j-6*↑(extent mask x y)
  by_cases p : i<102
  · have q : i=100 ∨ i=101 := by unfold i;unfold lastBit at hj;split at hj <;> omega
    have u : g=true := by cases g <;> unfold lastBit at hj <;> simp at * <;> omega
    rw [show j=6*↑(extent mask x y)+i by unfold i;omega,h _ (by omega) p,u]
    rcases q with e|e <;> rw [e] <;> decide
  change Feedback.seed _ _ i=false
  rw [Feedback.seed,if_neg (by omega),if_neg p]

private theorem marker (mask : Mask) (x y : Nat) (g : Bool) (i : Int) :
    install mask x y g i=(if i=tag (extent mask x y) then true else base mask x y g i) := by
  simp only [base,board,seed,put,install,Feedback.Wall.place,tag,extent]
  split <;> split <;> first | rfl | omega

theorem edge (mask : Mask) (x y : Nat) (g : Bool) (t : Nat) :
    Edge (run (install mask x y g) t) (tag (extent mask x y)+t) := by
  apply front
  constructor
  · rw [marker,if_pos rfl]
  intro j hj
  rw [marker,if_neg (by omega)]
  apply (original mask x y g).2
  unfold tag at hj;unfold lastBit;split <;> omega

theorem Matches.recover (a : Matches mask x y g t z) (ht : t≤1040*max x y+8)
    (hb : tag (extent mask x y)+t≤b) : Choice.Index.read z b=(extent mask x y,t) := by
  let m := extent mask x y
  let e := 18*m+138+t
  let h := (6*↑m+lastBit g+t).toNat
  have k : t+64≤6*m := by have := room mask x y;unfold m;omega
  have eq : (e : Int)=tag m+t := by unfold e tag;omega
  have l : (h : Int)=6*↑m+lastBit g+t := by unfold h lastBit;split <;> omega
  have r : h≤e/2 := by unfold e;unfold lastBit at l;split at l <;> omega
  have y0 : 6*↑(extent mask x y)+99+t≤h := by
    change 6*↑m+99+t≤h
    unfold lastBit at l;split at l <;> omega
  have v : last z b=e := by
    have p : Edge (run (install mask x y g) t) e := by rw [eq];exact edge mask x y g t
    refine last_eq ((a _ (by omega)).trans p.1) (by unfold m at eq;omega) ?_
    intro i u _
    rw [a _ (by omega),p.2 _ (by omega)]
  have clear (i : Nat) (u : h≤i) (p : i≤e/2) : z i=run (base mask x y g) t i := by
    rw [a _ (by omega)]
    apply light_cone
    intro j _ hj
    rw [marker,if_neg]
    change j≠tag m
    unfold e at p
    unfold tag;omega
  have w : last z (e/2)=h := by
    have q : Edge (run (base mask x y g) t) h := by rw [l];exact front (original mask x y g) t
    refine last_eq ((clear h (by omega) r).trans q.1) r ?_
    intro j p u
    rw [clear _ (by omega) u,q.2 _ (by omega)]
  change Choice.Index.read z b=(m,t)
  simp only [Choice.Index.read,v,w]
  have p : (e-h-37)/12=m := by unfold e;unfold lastBit at l;split at l <;> omega
  rw [p,show e-(18*m+138)=t by unfold e;omega]

end Rule30.Two.RelayTrack

import Rule30.TwoSixValveALURun

/-!
Intervene on a stored arithmetic digit rather than the header.
The edited carry site is west of every earlier ray and east of
the final sentinel. Its own address does not move, even if later
addresses move. The old program, old log and 17-cell header survive.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray.Field (Board Calibrated)
open Log (Holds address)
open Ruler (frame)

def touch (s : Board) (i : Nat) : Board :=
  ⟨force s.row (s.tap i) (!s.read i),s.width⟩

theorem exactly (s : Board) (i : Nat) (j : Int) :
    (touch s i).row j≠s.row j ↔ j=s.tap i := by
  by_cases b : j=s.tap i <;> simp [b,touch,force,Board.read]

theorem front (s : Board) (i : Nat) :
    Rightmost (touch s i).row s.row (s.tap i) := by
  refine ⟨(exactly ..).mpr rfl,?_⟩
  intro j l
  simp only [touch,force,if_neg (by omega : ¬j=s.tap i)]

variable {s : Board} {i j o d : Nat} {w : List Nat}

theorem west (h : Calibrated s) (r : Head s) (l : 8≤i) : s.tap i< -2 := by
  obtain ⟨k,a⟩ := Nat.pow_dvd_pow 2 l
  have m : image (s.after (2^i)).row=image s.row := by rw [shifted h,a];exact turns r k
  have b := (h.rays i).1
  rw [Nat.one_mul] at b
  by_cases v : s.tap i< -2
  · exact v
  let u := (s.tap i+2).toNat
  have e : (-2:Int)+↑u=s.tap i := by unfold u;omega
  have z := congrArg (fun q : Nat => q.testBit u) m
  dsimp only at z
  rw [encoded (h.after _),encoded h,e] at z
  exact False.elim (b z)

theorem calibrated (h : Calibrated s) (l : s.tap i< -2)
    (t : i<j) (z : s.read j=true) : Calibrated (touch s i) := by
  obtain ⟨k,b,g⟩ := h.endAt
  have p : k≤s.tap j := Int.le_of_not_gt (fun a => Bool.noConfusion (z.symm.trans (g.2 _ a)))
  have a := h.rays.earlier t
  obtain ⟨u,f⟩ := h.head
  exact ⟨⟨u,fun m e => ((front s i).2 m (by omega)).trans (f m e)⟩,
    k,b,(by simp only [touch,force,if_neg (by omega : ¬k=s.tap i)];exact g.1),fun m e =>
      by simp only [touch,force,if_neg (by omega : ¬m=s.tap i)];exact g.2 _ e⟩

theorem preserved (h : Calibrated s) (a : Calibrated (touch s i)) (r : Head s)
    (l : 8≤i) : Head (touch s i) := by
  obtain ⟨u,f⟩ := r
  have z := west h ⟨u,f⟩ l
  refine ⟨u,?_⟩
  rw [←f]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [encoded a,encoded h]
  exact (front s i).2 _ (by omega)

theorem initial (h : Calibrated s) (a : Calibrated (touch s i)) (l : j<i) :
    (touch s i).read j=s.read j := by
  have f := Ruler.front (front s i) (1*2^j)
  have e := h.rays.earlier l
  have k := h.rays j
  have u : (touch s i).tap j=s.tap j := by
    apply Rightmost.unique (a.rays j)
    constructor
    · rw [f.2 _ e,(front s i).2 _ e]
      exact k.1
    intro v g
    rw [f.2 _ (by omega),(front s i).2 _ (by omega)]
    exact k.2 _ g
  rw [Board.read,u]
  exact (front s i).2 _ e

theorem toggled (h : Calibrated s) (a : Calibrated (touch s i)) :
    (touch s i).read i= !s.read i := by
  have f := Ruler.front (front s i) (1*2^i)
  have k := h.rays i
  have u : (touch s i).tap i=s.tap i := by
    apply Rightmost.unique (a.rays i)
    constructor
    · exact (show ∀ a b c d : Bool, a≠b → b≠c → d≠c → a≠d by decide)
        _ _ _ _ f.1 k.1 (front s i).1
    intro v g
    rw [f.2 _ g,(front s i).2 _ g]
    exact k.2 _ g
  rw [Board.read,u]
  simp [touch,force]

theorem safe (h : Holds s o (w++[d])) (r : Head s) (l : 8≤address o w.length) :
    Calibrated (touch s (address o w.length)) := by
  have b : s.read (address o (w++[d]).length)=true := first_one h
  apply calibrated h.good (west h.good r l) _ b
  simp only [address,List.length_append,List.length_singleton]
  omega

end Rule30.Two.Six.Valve.Relay

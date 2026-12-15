import Rule30.TwoRayFieldStep

/-!
Keep only the prefix needed to hold the first record. Put a single
isolated one followed by a zero immediately to its left. The stored
table and all its future steps survive the change of orbit.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler
open Stored (room input)
open Transit.Post (marker ray rays)

def depth (w : List Bool) := Fast.distance (w.length-1)
def left (w : List Bool) : Int := 14-depth w-2
def data (w : List Bool) :=
  let d := depth w
  let a := Packet.evolve (2^d) (Fast.phase w)
  true :: false :: List.ofFn (fun j : Fin (d+1) => a.testBit j.val)

private def empty : Period := ⟨[false],by decide⟩

def encoder : Encoding where
  left := empty
  right := empty
  start := left
  data := data

def board (w : List Bool) : Board := ⟨encoder.row w,depth w+2⟩

theorem width (w : List Bool) : (encoder.data w).length=depth w+3 := by
  simp [encoder,data]

theorem address (w : List Bool) : 14-(depth w : Int)=ray (w.length-1) := Fast.coordinate _

theorem edge (w : List Bool) : Center.Edge (board w).row (left w) := by
  constructor
  · change encoder.row w (left w)=true
    simp [Encoding.row,encoder,data]
  intro i l
  change encoder.row w i=false
  simp [Encoding.row,encoder,l,empty,Period.read]

theorem isolated (w : List Bool) : (board w).row (left w+1)=false := by
  change encoder.row w (left w+1)=false
  have h : ¬left w+1<left w := by omega
  simp [Encoding.row,encoder,data,h,show left w+1-left w=1 by omega,show (1:Int)<↑(depth w)+1+1+1 by omega]

theorem kept (w : List Bool) (j : Int) (b : ray (w.length-1)≤j) :
    (board w).row j=bank (Stored.phase w) j := by
  let d := depth w
  let a := Stored.phase w
  have c : 14-(d:Int)≤j := by rw [show 14-(d:Int)=ray (w.length-1) from address w];assumption
  have q : ¬ j<left w := by unfold left;unfold d at *;omega
  have h : Packet.Has marker (14-d) ((j-(14-d)).toNat+1+2*a) (2^d) := by
    intro i _
    rw [Nat.testBit_two_pow,marker]
    exact decide_eq_decide.mpr (by omega)
  change encoder.row w j=bank a j
  rw [Encoding.row]
  change (if j<left w then _ else let k := (j-left w).toNat
    if u : k<(encoder.data w).length then (encoder.data w).get ⟨k,u⟩ else empty.read _)=_
  rw [if_neg q]
  dsimp only
  split
  · rename_i l
    rw [width] at l
    have e : (j-left w).toNat=(j-(14-d)).toNat+2 := by unfold left;unfold d at *;omega
    simp only [List.get_eq_getElem,encoder,data,← Fast.packed,e,List.getElem_cons_succ,
      List.getElem_ofFn]
    have z := h.after (m:=(j-(14-d)).toNat+1) a (Nat.le_refl _) (j-(14-d)).toNat
      (Nat.lt_succ_self _)
    rw [show 14-(d:Int)+↑a+↑(j-(14-d)).toNat=j+a by omega] at z
    exact z
  rename_i l
  rw [width] at l
  rw [show ∀ k, empty.read k=false by simp [empty,Period.read]]
  exact (Transit.Post.empty a j (by unfold left at *;omega)).symm

variable {m : Nat} {s : Board} {p : Table m} {c : State m}

/-- Any finite continuation to the left of the last record address
works, even if it changes every later address and instruction date. -/
theorem extend (h : ∃ l, 14-(s.width : Int)≤l ∧ Center.Edge s.row l)
    (e : ∀ j≥ray (room c-1), s.row j=bank (Stored.boot p c) j) : Ready s p c := by
  have r : 5<room c-1 := by unfold room size;omega
  have l := rays.earlier r
  rw [positions.2.2] at l
  have u : Calibrated s := ⟨⟨_,fun j a => e j (by omega)⟩,h⟩
  refine ⟨u,fun i b => ?_⟩
  have g : ray (room c-1)≤ray i := by
    rcases Nat.eq_or_lt_of_le (show i≤room c-1 by omega) with d|d
    · rw [d];exact Int.le_refl _
    exact Int.le_of_lt (rays.earlier d)
  rw [Board.read,u.agreement (Stored.boot p c) i (fun j k => e j (by omega)),e _ g]
  exact Stored.init p c i b

theorem start (p : Table m) (c : State m) : Ready (board (input p c)) p c := by
  apply extend
  · exact ⟨left _,by simp only [left,board];omega,edge _⟩
  intro j l
  rw [← Stored.phase_input]
  apply kept
  rwa [Stored.input,List.length_ofFn]

theorem trajectory (p : Table m) (c : State m) (n : Nat) :
    Ready (iterateSource Board.advance (board (input p c)) n) p (iterateSource (step p) c n) :=
  (start p c).trajectory n

theorem correct (p : Table m) (c : State m) :
    let s := board (input p c)
    Halts (step p) (stopped p) c ↔ ∃ n, frame s.row (s.clock n) (s.tap 6)=true :=
  (start p c).correct

end Rule30.Two.Ray.Field

import Rule30.TwoReachEastDuplexRead

/-!
Preparing an autonomous stream with one command reversed reproduces
the same entire physical row as a live one-site intervention at the
instant its command arrives. No assumption about an eastern cutoff
is required. The packet comparison then persists at every subsequent
handoff, including after an arbitrary common continuation.
-/
namespace Rule30.Two.Reach.East.Switch
open Feedback.Five
open Feedback.Five.Serial (Input words)
open First.Dense (row tape drop)
open Recurrent (frame frame_add toggle)

def flip (f : Input) (k : Nat) : Input := fun i => if i=k then !f i else f i

theorem after (f : Input) (k : Nat) :
    drop (drop (flip f k) k) 1=drop (drop f k) 1 := by
  funext i
  rw [drop,drop,drop,drop,flip,if_neg (by omega)]

theorem before (f : Input) (s : State) (k : Nat) (i : Int) (h : -57*(k:Int)≤i) :
    row (flip f k) s i=row f s i := by
  have e : words (flip f k) k=words f k :=
    List.map_congr_left (fun j l => if_neg (Nat.ne_of_lt (List.mem_range.mp l)))
  by_cases g : i<0
  · rw [row,row,if_pos g,if_pos g,First.Dense.initial (flip f k) k Dwell.profile i (by omega) g,
      First.Dense.initial f k Dwell.profile i (by omega) g,e]
  rw [row,row,if_neg g,if_neg g]

def atSlot (f : Input) (s : State) (k : Nat) := frame (row f s) (3*k)

theorem exact (f : Input) (s : State) (k : Nat) :
    atSlot (flip f k) s k=toggle (atSlot f s k) (-1) := by
  funext i
  by_cases g : i<0
  · have a := First.Dense.next (First.Dense.visit (flip f k) s k).2
    have b := (First.Dense.next (First.Dense.visit f s k).2).reverse
    have d : drop (flip f k) k 0=(!drop f k 0) := by simp [drop,flip]
    rw [after,d] at a
    exact (a.base i g).trans (b.base i g).symm
  rw [toggle,if_neg (by omega),atSlot,atSlot,frame,frame]
  apply light_cone
  intro j lo _
  exact before _ _ _ j (by omega)

/-- Exact equivalence of the complete physical rows, before recentering. -/
theorem physical (f : Input) (s : State) (k : Nat) :
    run (row (flip f k) s) (39*k)=First.Dense.edited f s k := by
  funext i
  have h := congrFun (exact f s k) (i+18*k)
  unfold atSlot frame toggle at h
  dsimp only at h
  rw [show 13*(3*k)=39*k by omega,show i+18*k-6*↑(3*k:Nat)=i by omega] at h
  rw [First.Dense.edited,First.Dense.wire,toggle,h]
  split <;> split <;> first | rfl | omega

theorem packet_eq {x y u v : Row} {s r : State} (a : Held x u s) (b : Held y v r) :
    (∀ i : Nat, i<8 → x i=y i) ↔ s=r := by
  constructor
  · intro h
    have sep : ∀ p q : State,
        (∀ i : Fin 8, (packet p).testBit i.val=(packet q).testBit i.val) → p=q := by
      decide +kernel
    apply sep
    intro i
    rw [a.data _ i.isLt,b.data _ i.isLt,Int.zero_add,h _ i.isLt]
  rintro rfl i l
  simpa only [Int.zero_add] using (a.data i l).symm.trans (b.data i l)

theorem injective (w : List Bool) (u v : State) : eval w u=eval w v ↔ u=v := by
  induction w generalizing u v with
  | nil => exact Iff.rfl
  | cons b w ih =>
    rw [eval,eval,ih]
    exact Barrington.Edits.injective b u v

theorem later (f : Input) (s : State) (k m : Nat) :
    (∀ i : Nat, i<8 → atSlot (flip f k) s (k+1+m) i=atSlot f s (k+1+m) i) ↔
      act (!f k) (eval (words f k) s)=act (f k) (eval (words f k) s) := by
  have a := (First.Dense.next (First.Dense.visit f s k).2).reverse.next
  have b := (First.Dense.next (First.Dense.visit f s k).2).next
  have c := packet_eq (First.Dense.advance a m) (First.Dense.advance b m)
  rw [injective,show drop f k 0=f k by simp [drop]] at c
  unfold atSlot
  rw [show 3*(k+1+m)=3*k+3+3*m by omega,frame_add,frame_add,frame_add,frame_add]
  have z := exact f s k
  unfold atSlot at z
  rw [z]
  exact c

end Rule30.Two.Reach.East.Switch

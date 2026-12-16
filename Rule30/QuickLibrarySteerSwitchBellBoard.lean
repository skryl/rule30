import Rule30.QuickLibrarySteerSwitchBellPort

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! Install all instructions on the new terminal edge. The
same two-site seam works because the new loader agrees with
the old wall above the last possible instruction cell. -/

def layout (j : Int) : List Op → Row
  | [] => edge j
  | o::v => splice (j-114) (preload j (layout (j-30) v)) (stencil j o)

theorem ceiling (j : Int) (v : List Op) (i : Int) (l : j-3<i) : layout j v i=wall j i := by
  cases v with
  | nil => exact upper _ _ (by omega)
  | cons o v => rw [layout,splice,if_neg (by omega),stencil,if_neg (by omega)]

theorem line (j : Int) (v : List Op) (i : Int) (l : j-33<i) :
    layout (j-30) v i=run (wall j) 81 i := by
  rw [aligns,ceiling _ _ _ (by omega)]

variable {x : Row} {j : Int} {o : Op} {s : Bool}

theorem overlay (h : Stage x j o s) (v : List Op) (t : Nat) (l : t≤81) :
    run (splice (j-114) (preload j (layout (j-30) v)) x) t=
      splice (j-114+↑t) (run (preload j (layout (j-30) v)) t) (run x t) := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.add_zero];rfl
  | succ t ih =>
    obtain ⟨a,b⟩ := h.seam t l
    have u := (Back.restore (line j v)).2 t (by omega)
    rw [run,ih (by omega),run,run,show j-114+↑(t+1:Nat)=j-114+↑t+1 by omega]
    apply splice_step
    · rw [preload,u _ (by omega),show j-114+↑t+1=j-113+↑t by omega,a]
    rw [preload,u _ (by omega),show j-114+↑t+2=j-112+↑t by omega,b]

theorem transfer (h : Stage x j o s) (v : List Op) :
    run (splice (j-114) (preload j (layout (j-30) v)) x) 81=
      splice (j-33) (layout (j-30) v) (run x 81) := by
  rw [overlay h _ _ (by decide),preload,(Back.restore (line j v)).1,
    show j-114+↑(81:Nat)=j-33 by omega]

structure Board (x : Row) (j : Int) (v : List Op) (s : Bool) : Prop where
  west : ∀i<j,x i=layout j v i
  east : Has x j (Duet.length s) (Duet.bits s)

variable {x : Row} {j : Int} {o : Op} {s : Bool} {v : List Op}

theorem Board.data (h : Board x j v s) : x (j+1)=s := by
  have e := h.east 1 (by cases s <;> decide)
  rw [Int.natCast_one] at e
  rw [←e];cases s <;> decide

theorem Board.instruction (h : Board x j (o::v) s) : Has x (j-9) 7 o.word := by
  intro k l
  rw [h.west _ (by omega),layout,splice,if_neg (by omega),stencil,if_pos (by omega),
    show (j-9+↑k-(j-9)).toNat=k by omega]

theorem Board.stage (h : Board x j (o::v) s) : Stage (bare x j o) j o s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro k l
  rw [bare,if_neg (by omega),h.east k l]

theorem Board.split (h : Board x j (o::v) s) :
    x=splice (j-114) (preload j (layout (j-30) v)) (bare x j o) := by
  funext i
  by_cases e : i<j
  · rw [h.west _ e,layout,splice,splice,bare,if_pos e]
  rw [splice,if_neg (by omega),bare,if_neg e]

theorem Board.next (h : Board x j (o::v) s) :
    Board (run x 81) (j-30) v (o.act s) := by
  have q := h.stage.step
  rw [h.split,transfer h.stage]
  constructor
  · intro i l
    rw [splice]
    split
    · rfl
    rw [q.below _ l,ceiling _ _ _ (by omega)]
  intro i l
  rw [splice,if_neg (by omega),q.window _ l]

theorem Board.prefixRun (w : List Op) (h : Board x j (w++v) s) :
    Board (run x (81*w.length)) (j-30*↑w.length) v (eval w s) := by
  induction w generalizing x j s with
  | nil => simpa [run,eval] using h
  | cons o w ih =>
    have q := ih h.next
    rw [List.length_cons,eval,show 81*(w.length+1)=81+81*w.length by omega,
      run_add,show j-30*↑(w.length+1:Nat)=j-30-30*↑w.length by omega]
    exact q

end Rule30.Quick.Seven.Library.Steer.Switch.Bell

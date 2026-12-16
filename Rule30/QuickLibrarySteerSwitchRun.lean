import Rule30.QuickLibrarySteerSwitchDeck

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! On one ordinary orbit every 81 ticks bring the next
instruction and the previous instruction's generated result. -/

structure Ready (x : Row) (j : Int) (v : List Op) (s : Bool) : Prop where
  west : ∀i<j,x i=deck j v i
  east : Has x j (Duet.length s) (Duet.bits s)

def eval : List Op → Bool → Bool
  | [],s => s
  | o::v,s => eval v (o.act s)

def bare (x : Row) (j : Int) (o : Op) : Row :=
  fun i => if i<j then stencil j o i else x i

variable {x : Row} {j : Int} {o : Op} {s : Bool} {v : List Op}

theorem Ready.data (h : Ready x j v s) : x (j+1)=s := by
  have e := h.east 1 (by cases s <;> decide)
  rw [Int.natCast_one] at e
  rw [←e];cases s <;> decide

theorem Ready.instruction (h : Ready x j (o::v) s) : Has x (j-9) 7 o.word := by
  intro k l
  rw [h.west _ (by omega),deck,splice,if_neg (by omega),stencil,if_pos (by omega),
    show (j-9+↑k-(j-9)).toNat=k by omega]

theorem Ready.stage (h : Ready x j (o::v) s) : Stage (bare x j o) j o s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro k l
  rw [bare,if_neg (by omega),h.east k l]

theorem Ready.split (h : Ready x j (o::v) s) :
    x=splice (j-114) (preload j (deck (j-30) v)) (bare x j o) := by
  funext i
  by_cases e : i<j
  · rw [h.west _ e,deck,splice,splice,bare,if_pos e]
  rw [splice,if_neg (by omega),bare,if_neg e]

theorem Ready.next (h : Ready x j (o::v) s) :
    Ready (run x 81) (j-30) v (o.act s) := by
  have q := h.stage.step
  rw [h.split,h.stage.transfer]
  constructor
  · intro i l
    rw [splice]
    split
    · rfl
    rw [q.below _ l,upper _ _ _ (by omega)]
  intro i l
  rw [splice,if_neg (by omega),q.window _ l]

theorem Ready.prefixRun (w : List Op) (h : Ready x j (w++v) s) :
    Ready (run x (81*w.length)) (j-30*↑w.length) v (eval w s) := by
  induction w generalizing x j s with
  | nil => simpa [run,eval] using h
  | cons o w ih =>
    have q := ih h.next
    rw [List.length_cons,eval,show 81*(w.length+1)=81+81*w.length by omega,
      run_add,show j-30*↑(w.length+1:Nat)=j-30-30*↑w.length by omega]
    exact q

theorem Ready.output (h : Ready x j v s) :
    Send (run x (81*v.length)) (j-30*↑v.length) (eval v s) := by
  have q := Ready.prefixRun (v:=[]) v (by rw [List.append_nil];exact h)
  exact ⟨q.west,q.east⟩

theorem Ready.generated (w : List Op) (h : Ready x j (w++v) s) :
    run x (81*w.length) (j-30*↑w.length+1)=eval w s :=
  (h.prefixRun w).data

end Rule30.Quick.Seven.Library.Steer.Switch

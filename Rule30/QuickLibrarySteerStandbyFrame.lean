import Rule30.QuickLibrarySteerStandbyPulse

namespace Rule30.Quick.Seven.Library.Steer.Standby
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! One complete visit, including the seventeen internal
ticks and the restored western half. -/

structure Board (x : Row) (s : Bool) : Prop where
  clock : West x 0
  label : Has x 0 10 (code s)

def frame (x : Row) (d : Request) : Nat → Row
  | 0 => x
  | t+1 => Rule30.step (arrive (frame x d t) d t)

structure Node (x : Row) (r : Mode) (t : Nat) : Prop where
  clock : West x t
  label : ∃z∈(book r t).2,Has x 0 (book r t).1 z

variable {x : Row} {s : Bool} {d : Request} {t : Nat}

theorem Node.next (h : Node x (choose s d) t) (e : t<18) :
    x 0=(film (choose s d)).testBit t ∧
      Node (Rule30.step (arrive x d t)) (choose s d) (t+1) := by
  obtain ⟨z,p,a⟩ := h.label
  have g := checked (choose s d) ⟨t,e⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨⟨b,f⟩,u⟩ := g.2 z p
  have m := a 0 (by omega)
  rw [Int.natCast_zero,Int.add_zero,b] at m
  refine ⟨m.symm,tick (west h.clock d) (by rw [atZero,←m];exact g.1.2),?_⟩
  have v := Cone.choices (prefixOne (west h.clock d) (data e a f)) u
  rwa [show (-1:Int)+↑(1:Nat)=0 by decide] at v

theorem Board.visit (h : Board x s) (d : Request) (t : Nat) (e : t≤18) :
    Node (frame x d t) (choose s d) t := by
  induction t with
  | zero =>
    refine ⟨h.clock,?_⟩
    rw [(ends s d).1];exact ⟨code s,List.mem_cons_self,h.label⟩
  | succ t ih => exact ((ih (by omega)).next e).2

theorem Board.read (h : Board x s) (d : Request) (t : Nat) (e : t<18) :
    frame x d t 0=(film (choose s d)).testBit t := ((h.visit d t (by omega)).next e).1

theorem Board.next (h : Board x s) (d : Request) :
    Board (frame x d 18) (heard s d) := by
  have a := h.visit d 18 (by decide)
  have p := a.label
  rw [(ends s d).2.1] at p
  refine ⟨west0 _ a.clock,?_⟩
  simpa using p

theorem frame_zero (x : Row) (t : Nat) : frame x 0 t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : arrive (frame x 0 t) 0 t=frame x 0 t := by
      funext i
      have f : input 0 t=false := by simp [input]
      simp [arrive,f]
    rw [frame,h,ih];rfl

end Rule30.Quick.Seven.Library.Steer.Standby

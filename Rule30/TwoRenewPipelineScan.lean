import Rule30.TwoRenewPipelineWire
import Rule30.TwoRenewPipelineDigits

/-!
Raw operands, signed results and DECJZ residuals of all high places.
Each is sampled on the same single physical trajectory.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode last Word advance)
open Feedback.Five Feedback Recurrent
open Control hiding Word

def serial : Word → Device
  | [] => Device.skip
  | d::w => (gate false d).seq (serial w)

def sample (x : Row) : Nat → Nat → Int → Word
  | 0,_,_ => []
  | k+1,t,j => run x t j::sample (frame x 8) k t j

def Scan (x y : Row) (w : Word) (m : Mode) :=
  (serial w).Live x y (label m)

theorem cost (w : Word) : (serial w).cost=8*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [serial,Device.cost_seq,ih,show (gate false d).cost=8 by rfl,List.length_cons]
    omega

theorem act (w : Word) (m : Mode) : (serial w).action (label m)=label (last w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons d w ih => rw [serial,Device.apply_seq,high_step,ih,last]

variable {x y : Row} {w u v : Word} {m : Mode} {d : Bool}

theorem Scan.first (h : Scan x y (d::w) m) :
    (gate false d).Live x (Dense.load (serial w).tape y) (label m) :=
  (Device.Live.split (d:=gate false d) (e:=serial w) h).1

theorem Scan.next (h : Scan x y (d::w) m) : Scan (frame x 8) y w (advance d m) := by
  have r := (Device.Live.split (d:=gate false d) (e:=serial w) h).2
  rw [high_step] at r
  exact r

theorem Scan.resume (h : Scan x y w m) :
    Held (frame x (8*w.length)) y (label (last w m)) := by
  rw [←act,←cost]
  exact (serial w).run h

theorem Scan.suffix (h : Scan x y (u++v) m) :
    Scan (frame x (8*u.length)) y v (last u m) := by
  induction u generalizing x m with
  | nil => rwa [List.length_nil,Nat.mul_zero,frame_zero,last]
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,last]
    exact ih h.next

theorem Scan.prefix (h : Scan x y (u++v) m) : ∃ r, Scan x r u m := by
  have t : (serial (u++v)).tape=(serial u).tape++(serial v).tape := by
    clear h
    induction u with
    | nil => rfl
    | cons d u ih =>
      rw [List.cons_append,serial,serial,Device.seq,Device.seq]
      simp [ih]
  refine ⟨Dense.load (serial v).tape y,?_⟩
  rw [Scan,Device.Live,←Device.tape_append,←t]
  exact h

theorem Scan.read (h : Scan x y w m) :
    sample x w.length 0 (-1)=w ∧
    sample x w.length 3 2=transform w m ∧
    sample x w.length 4 3=minus (transform w m) (spill m) := by
  induction w generalizing x m with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨l,e,_,f⟩ := higher h.first
    obtain ⟨a,b,c⟩ := ih h.next
    rw [List.length_cons,sample,sample,sample,run,l,e,f,a,b,c,
      transform,minus_cons,spill_step]
    exact ⟨rfl,rfl,rfl⟩

end Rule30.Two.Renewal.Pipeline

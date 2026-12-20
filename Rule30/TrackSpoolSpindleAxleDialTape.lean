import Rule30.TrackSpoolSpindleAxleDialGate

/-!
Independent control slots and ordinary weighted commands can alternate
on the very same tape. Every stroke preserves all unconsumed sites.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Packet (Has trit)
open Weighted (Op Q seam)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

inductive Part where
  | op (c : Op)
  | slot (u d : Bool)

def size : Part → Nat
  | .op c => Weighted.width c
  | .slot .. => 362
def bits : Part → Nat
  | .op c => Weighted.code c
  | .slot u d => word u d
def ticks : Part → Q → Nat
  | .op c,q => 12*Weighted.units c q
  | .slot ..,_ => 240
def change : Part → Q → Q
  | .op c,q => Weighted.act c q
  | .slot u d,q => turn u d q

abbrev Program := List Part
def cells : Program → Nat
  | [] => 0
  | c::w => size c+cells w
def finish : Program → Q → Q
  | [],q => q
  | c::w,q => finish w (change c q)
def time : Program → Q → Nat
  | [],_ => 0
  | c::w,q => ticks c q + time w (change c q)
def Tape (x : Row) (j : Int) : Program → Prop
  | [] => Weighted.Tape x j []
  | c::w => Has x (j-↑(size c)) (size c) (bits c) ∧ Tape x (j-↑(size c)) w

structure Start (x : Row) (j : Int) (q : Q) (w : Program) : Prop where
  tape : Tape x j w
  reg : Has x j 16 (trit.state q)

variable {x y : Row} {j : Int} {q : Q} {c : Part} {p w : Program} {u d : Bool}

theorem sound (c : Part) (r : Fin 3) :
    ∃s,let a := mix (seam r) 24 (bits c)
       Packet.agree (size c) (Packet.evolve a 12) a=true ∧
       Packet.agree 24 (a >>> size c) (seam s)=true := by
  cases c with
  | op c => exact ⟨_,Weighted.join_ok r c⟩
  | slot u d => exact ⟨0,(usable r u d).1,(usable r u d).2.1⟩

theorem Tape.stable (h : Tape x j w) : Stable x j := by
  induction w generalizing j with
  | nil => exact Weighted.Tape.safe (cs:=[]) h
  | cons c w ih =>
    rw [Tape] at h
    obtain ⟨v,r,l⟩ := ih h.2
    have a := join l h.1
    rw [Nat.add_comm] at a
    obtain ⟨s,e⟩ := sound c r
    obtain ⟨f,g⟩ := Weighted.valid_tail a e
    refine ⟨?_,s,?_⟩
    · intro i p
      by_cases b : i<j-↑(size c)-24
      · exact v i b
      exact g i (by omega) (by omega)
    rwa [show j-↑(size c)-24+↑(size c)=j-24 by omega] at f

theorem Tape.copy (h : Tape x j w) (e : Below y x j) : Tape y j w := by
  induction w generalizing j with
  | nil =>
    have z := Weighted.Tape.shift (cs:=[]) h 0 (y:=y) (by
      intro i l
      rw [Int.add_zero,e i l])
    rw [Int.add_zero] at z
    exact z
  | cons c w ih =>
    rw [Tape] at h ⊢
    refine ⟨?_,ih h.2 (e.part (by omega))⟩
    intro i p
    rw [e _ (by omega),h.1 i p]

theorem Start.slot (h : Start x j q (.slot u d::w)) : Seat x (j-362) u d q := by
  refine ⟨(Tape.stable (w:=w) h.tape.2),h.tape.1,?_⟩
  rw [Int.sub_add_cancel]
  exact h.reg

theorem Start.step (h : Start x j q (c::w)) :
    Start (frame x (ticks c q)) (j-↑(size c)) (change c q) w := by
  have s := h.tape
  rw [Tape] at s
  have a : Result x (frame x (ticks c q)) (j-↑(size c)) (change c q) := by
    cases c with
    | slot u d => exact h.slot.normal
    | op c =>
      have u := s.2.stable
      obtain ⟨r,l⟩ := u.2
      have t := s.1.append (m:=16) (b:=trit.state q) (by
        rw [Int.sub_add_cancel]
        exact h.reg)
      exact pass u l (join l t) (Weighted.gates r c q)
  exact ⟨s.2.copy a.1,a.2⟩

theorem Start.replace (h : Start x j q (.slot u d::w)) (b : Bool) :
    Start (frame (revised x (j-362) u b q) (rest u)) (j-362) (turn u b q) w := by
  have z := h.slot.write b
  exact ⟨Tape.copy (w:=w) h.tape.2 z.1,z.2⟩

theorem Start.skip (p : Program) (h : Start x j q (p++w)) :
    Start (frame x (time p q)) (j-↑(cells p)) (finish p q) w := by
  induction p generalizing x j q with
  | nil => simpa [time,cells,finish,Ruler.origin] using h
  | cons c p ih =>
    rw [List.cons_append] at h
    rw [cells,time,finish,Ruler.add,show j-↑(size c+cells p:Nat)=j-↑(size c)-↑(cells p) by omega]
    exact ih h.step

theorem plus (p w : Program) (q : Q) :
    cells (p++w)=cells p+cells w ∧
    time (p++w) q=time p q+time w (finish p q) ∧
    finish (p++w) q=finish w (finish p q) := by
  induction p generalizing q with
  | nil => simp [time,cells,finish]
  | cons c p ih =>
    have l := ih (change c q)
    rw [List.cons_append,cells,cells,time,time,finish,finish,l.1,l.2.1,l.2.2]
    exact ⟨by omega,by omega,rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial

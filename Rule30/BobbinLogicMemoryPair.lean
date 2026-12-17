import Rule30.BobbinLogicMemoryCell

/-! One stored packet stream selects an arbitrary pair of short
continuations. The last two digits start at the marker. Their
descendants are accounted for explicitly in both branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Action (act below)
open Drift (Sends)
set_option Elab.async false

variable {w v a b c d : Tape}

theorem pair.join (p : pair w a b) (q : pair v c d) :
    pair (w++v) (a++c) (b++d) := by
  refine ⟨p.1.join q.1,?_⟩
  rw [Suffix.rotate,List.map_append]
  exact p.2.join q.2

theorem pair.empty : pair [] [] [] :=
  ⟨Sends.empty _,Sends.empty _⟩

theorem pair.left (a : Tape) : pair (a.flatMap Memory.left) a [] := by
  induction a with
  | nil => exact empty
  | cons r a ih => exact (left_ok r).join ih

theorem pair.right (a : Tape) : pair (a.flatMap Memory.right) [] a := by
  induction a with
  | nil => exact empty
  | cons r a ih => exact (right_ok r).join ih

def packet (a b : Tape) := a.flatMap left++b.flatMap right

theorem packet.valid (a b : Tape) : pair (packet a b) a b := by
  have h := (pair.left a).join (pair.right b)
  rwa [List.append_nil,List.nil_append] at h

theorem pair.first (p : pair w a b) :
    turns ⟨1,w++[1,3]⟩ 4=⟨3,a⟩ := by
  have h := p.1.join (show Sends [1,2,3,3] [1,3] [2,3,3,3] [] by
    unfold Sends;decide +kernel)
  have c := Scale.closes (p:=(1:Digit)) (q:=(3:Digit)) (i:=[1,2,3,3])
    (a:=w++[1,3]) (by rw [h.1];rfl)
  rw [h.2,List.append_nil] at c
  exact c

theorem pair.second (p : pair w a b) :
    turns ⟨2,Suffix.rotate 1 w++[2,4]⟩ 4=⟨0,b++[0]⟩ := by
  have h := p.2.join (show Sends [2,2,3,4] [2,4] [2,3,4,0] [0] by
    unfold Sends;decide +kernel)
  have c := Scale.closes (p:=(2:Digit)) (q:=(0:Digit)) (i:=[2,2,3,4])
    (a:=Suffix.rotate 1 w++[2,4]) (by rw [h.1];rfl)
  rw [h.2] at c
  exact c

end Rule30.ForwardLoom.Bobbin.Fifo.Memory

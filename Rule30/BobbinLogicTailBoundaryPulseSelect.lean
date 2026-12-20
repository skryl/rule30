import Rule30.BobbinLogicTailBoundaryPulseRun

/-! Select the pulse while discarding the four-mode value. All four
unmarked modes and the fifth, marked mode arrive on a common record.
The output has the ordinary operand register convention with inverted
polarity. This is a physical conversion on a single orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPulse.Select
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n : Nat} {j : Fin 5}

def value (j : Fin 5) := decide (j=4)
def pair : Fin 5 → Bits
  | 0 => (true,true)
  | 1 => (false,true)
  | 2 => (false,false)
  | _ => (true,false)

def input (j : Fin 5) := (stack (value j).toNat).reverse ++ label (pair j)
def word : Nat := 0xab
def lead := (digits "212121").reverse
def front := parse "01101000"
def code (j : Fin 5) := (false,!value j)
def gain (j : Fin 5) := 7+(value j).toNat
def body := front ++ Meter.Part.u4.word
def mark : Fin 5 → Trace
  | 0 => digits "21202"
  | 1 => digits "2121222020"
  | 2 => digits "212002"
  | 3 => digits "2122221"
  | _ => digits "212122212122221"

theorem test : ∀j : Fin 5,
    examine 6 word [] (input j) (lead.reverse++mark j)=true ∧ 4≤(input j).length := by
  decide +kernel

private theorem edge0 : Works (digits "21202") (digits "20021220122121") [false] 0 := by
  apply Field.single; decide +kernel

private theorem edge1 : Works (digits "20021220122121") (digits "20202") [true] 2 := by
  apply Field.single; decide +kernel

private theorem edge2 : Works (digits "20202") (digits "2002121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge3 : Works (digits "2121222020") (digits "2021201") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge4 : Works (digits "2021201") (digits "2002121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge5 : Works (digits "2002121") (digits "200212200") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge6 : Works (digits "212002") (digits "200212201221201") [false] 0 := by
  apply Field.single; decide +kernel

private theorem edge7 : Works (digits "200212201221201") (digits "20202") [true] 2 := by
  apply Field.single; decide +kernel

private theorem edge8 : Works (digits "2122221") (digits "202122") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge9 : Works (digits "212122212122221") (digits "202121212201220") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge10 : Works (digits "202121212201220") (digits "2002122212012202") [true] 1 := by
  apply Field.single; decide +kernel

theorem arrive (j : Fin 5) : Works (mark j) (label (code j)) front (gain j) := by
  intro x s n
  have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl
  · exact edge0.follow (edge1.follow (edge2.follow
    (Link.e21.follow (Link.e46.follow (Link.e10.follow
    (Link.e35.follow Link.e2))))))
  · exact edge3.follow (edge4.follow (edge5.follow
    (Link.e23.follow (Link.e46.follow (Link.e10.follow
    (Link.e35.follow Link.e2))))))
  · exact edge6.follow (edge7.follow (edge2.follow
    (Link.e21.follow (Link.e46.follow (Link.e10.follow
    (Link.e35.follow Link.e2))))))
  · exact edge8.follow (Link.e66.follow (edge5.follow
    (Link.e23.follow (Link.e46.follow (Link.e10.follow
    (Link.e35.follow Link.e2))))))
  · exact edge9.follow (edge10.follow (Link.e59.follow
    (Link.e41.follow (Link.e57.follow (Link.e35.follow
    (Link.e2.follow Link.e26))))))

theorem collect (j : Fin 5) : Works (mark j) (register (!value j)) body 21 := by
  have z : ∀j : Fin 5, gain j+Meter.Part.u4.gain (code j)=21 ∧
      label (Meter.Part.u4.move (code j))=register (!value j) := by decide +kernel
  rw [←(z j).1,←(z j).2]
  intro x s n
  exact Works.follow (arrive j) (Meter.Part.correct .u4 (code j))

def load (s : Tape) :=
  Rec.concat word.testBit 8 (Repeat.unscan lead (prefixTape body (reserve 21 s)))

theorem run (hn : 2≤n) (h : Meter.State x n (value j).toNat (pair j)) (d : drop x n=load s) :
    Mark (steps x 258) (n+386) (register (!value j)) ∧ drop (steps x 258) (n+386)=s := by
  have p : Future x n (input j) := by
    apply h.initial.future.join
    rw [List.length_reverse,stack,train_size]
    exact h.launch.future
  obtain ⟨w,z⟩ := Stage.unpack d
  obtain ⟨a,r⟩ := test j
  rw [past_irrelevant r _ _ _ (trace x n 4)] at a
  obtain ⟨m,t⟩ := Live.split (examine_ok hn w rfl p a)
  have k : drop (steps x 6) (n+8)=prefixTape body (reserve 21 s) := by
    rw [Repeat.before,show trace (steps x 6) (n+8) 6=lead from m,z,Repeat.packed]
  obtain ⟨u,v⟩ := packet (collect j) (by omega) ⟨t⟩ k
  have f : drop (steps x 6) (n+386)=reserve 21 s := endStock k
  have g : trace (steps (steps x 6) 252) (n+386) 252=stack 21 := u
  rw [show 258=6+252 by decide,steps_add]
  exact ⟨v,by rw [Repeat.before,g,f,reserve,Repeat.packed]⟩

end Field.Pair.BoundaryPulse.Select

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

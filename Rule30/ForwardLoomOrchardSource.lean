import Rule30.ForwardLoomOrchardCost

/-! The result applies after a complete first sweep of Beacon's
literal triple tape. The number of empty input triples is arbitrary. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon (Job program)
open Beacon.Source (State cfg atStep add tape writes stopped generated)

def tailWord (d : Nat) := true::copies (bits "011011110") (repeats d)
def emitted (v : Bool) (d : Nat) := v::(!v)::tailWord d
def begin (xs : List Job) := CTS.initial program (tape xs)
def cost (xs : List Job) (d : Nat) := 3*xs.length+(1899*3^d+10)

variable {xs : List Job} {v : Bool} {d : Nat}

theorem first (h : writes xs=emitted v d) :
    sweep (begin xs)=if v then high (repeats d) else low (repeats d) := by
  change atStep (CTS.initial program (tape xs)) (tape xs).length=_
  rw [Beacon.Source.size,generated,h]
  cases v <;> rfl

theorem firstRound (h : writes xs=emitted true d) :
    CTS.halted (rounds (begin xs) (18+2*d)) ∧
    ∀j<18+2*d,¬CTS.halted (rounds (begin xs) j) := by
  have a : ∀j,rounds (begin xs) (j+1)=rounds (high (repeats d)) j :=
    fun j => stepNext j (first h)
  refine ⟨?_,?_⟩
  · rw [show 18+2*d=17+2*d+1 by omega,a]
    exact (lastRound d).1
  have b := (lastRound d).2 (16+2*d) (by omega)
  rw [←a] at b
  exact fun j l => previous b (by omega)

theorem firstHalt (h : writes xs=emitted true d) :
    CTS.halted (atStep (begin xs) (cost xs d)) ∧
    ∀j<cost xs d,¬CTS.halted (atStep (begin xs) j) := by
  have a : atStep (begin xs) (3*xs.length)=high (repeats d) := by
    rw [←Beacon.Source.size]
    exact first h
  refine ⟨by rw [cost,add,a];exact (expires d).1,?_⟩
  intro j l z
  have u := stopped z (cost xs d-1-j)
  have e : 0<3^d := Nat.pow_pos (by decide)
  rw [←add,show j+(cost xs d-1-j)=3*xs.length+(1899*3^d+10-1) by unfold cost at *;omega,
    add,a] at u
  exact (expires d).2 _ (by omega) u

theorem productive (h : writes xs=emitted false d) (j : Nat) :
    rounds (begin xs) (4+2*j)=even (repeats d) ∧
    rounds (begin xs) (4+2*j+1)=odd (repeats d) := by
  have a : ∀i,rounds (begin xs) (i+1)=rounds (low (repeats d)) i :=
    fun i => stepNext i (first h)
  rw [show 4+2*j=3+2*j+1 by omega,a _ ,a _]
  exact cycle _ _

theorem endless (h : writes xs=emitted false d) :
    ¬Halts CTS.next CTS.halted (begin xs) := by
  rw [exhausted]
  rintro ⟨j,u⟩
  have a : ¬CTS.halted (rounds (begin xs) (4+2*j)) := by
    rw [(productive h j).1]
    change ¬(false::true::copies (bits "101") (repeats d))=[]
    simp
  exact previous a (by omega : j≤4+2*j) u

theorem outcome (h : writes xs=emitted v d) : Beacon.halts (tape xs) ↔ v=true := by
  cases v with
  | false => exact iff_of_false (endless h) (by decide)
  | true => exact iff_of_true ⟨_,(firstHalt h).1⟩ rfl

end Rule30.ForwardLoom.Orchard

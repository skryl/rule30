import Rule30.CompassQueueFlareMillSocketRead

/-!
Every productive return has replaced all four symbols. On the longer
halting route the next phase-zero queue is exactly another admitted
input, produced by appendants during the first eight commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
open Mill (Word)
set_option Elab.async false

def program : CTS.Program where
  size := 8
  positive := by decide
  rules p := [[true,false],[],[false],[true],[true],[true,false],[false],
    [true,true,true]][p.val]!

def tape (a b : Bool) : Word := [a,true,b,true]
def initial (a b : Bool) := CTS.initial program (tape a b)
def source (a b : Bool) (j : Nat) := iterateSource CTS.next (initial a b) j
def single : CTS.Config program := ⟨⟨0,by decide⟩,[false]⟩
def endStep (a : Bool) := if a then 17 else 9
def offset (j : Nat) := [5,6,16,19,28,34,37,39][j]!
def stamp (j : Nat) := 44*(j/8)+offset (j%8)
def reader (j : Nat) : Int := if j%8=2 ∨ j%8=4 ∨ j%8=6 then 41 else 25

variable {i j r : Nat} {a b : Bool}

theorem add (q : CTS.Config program) (i j : Nat) :
    iterateSource CTS.next q (i+j)=iterateSource CTS.next (iterateSource CTS.next q i) j := by
  induction i generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ i h => rw [Nat.succ_add,iterateSource,iterateSource,h]

theorem step (a b : Bool) (j : Nat) : source a b (j+1)=CTS.next (source a b j) := by
  rw [source,add];rfl

def writes (a b : Bool) : Nat → Word
  | 0 => []
  | j+1 =>
    let q := source a b j
    writes a b j++(if q.tape.head?=some true then program.rules q.phase else [])

theorem account (a b : Bool) (j : Nat) :
    (source a b j).tape=(tape a b++writes a b j).drop j := by
  induction j with
  | zero => simp [source,initial,iterateSource,writes,CTS.initial]
  | succ j ih =>
    rw [step,writes,←List.append_assoc,CTS.next]
    cases h : (source a b j).tape with
    | nil =>
      have l := congrArg List.length ih
      rw [h,List.length_nil,List.length_drop] at l
      simp only [List.head?_nil,reduceCtorEq,if_false,List.append_nil]
      rw [h,List.drop_eq_nil_of_le (by omega)]
    | cons c v =>
      have l : j<(tape a b++writes a b j).length := by
        by_cases r : j<(tape a b++writes a b j).length
        · exact r
        rw [h,List.drop_eq_nil_of_le (by omega)] at ih;contradiction
      rw [List.drop_append_of_le_length (by omega),←List.drop_drop,←ih,h]
      cases c <;> simp

theorem generated (a b : Bool) (l : 4≤j) :
    (writes a b j).drop (j-4)=(source a b j).tape := by
  rw [account,List.drop_append_eq_append_drop,List.drop_eq_nil_of_le
    (show (tape a b).length≤j from l),List.nil_append];rfl

theorem turn (a b : Bool) :
    source a b 8=if a then initial b true else single := by cases a <;> cases b <;> rfl

theorem rotated (j : Nat) : source true false (8+j)=source false true j := by
  rw [source,add];rfl

theorem repeats (r j : Nat) : source true true (8*r+j)=source true true j := by
  induction r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ r ih =>
    rw [show 8*(r+1)+j=8+(8*r+j) by omega,source,add]
    exact ih

theorem returned (r : Nat) : source true true (8*r)=initial true true := by
  simpa only [Nat.add_zero] using repeats r 0

theorem exhausted (e : (a && b)=false) :
    source a b (endStep a-1)=single ∧ CTS.halted (source a b (endStep a)) ∧
      ∀ j<endStep a,¬CTS.halted (source a b j) := by
  have t : ∀ a b : Bool,(a && b)=false → ∀ j : Fin 17,
      j.val<endStep a → (source a b j.val).tape≠[] := by decide +kernel
  refine ⟨?_,?_,fun j l => t a b e ⟨j,by unfold endStep at l;split at l <;> omega⟩ l⟩
  all_goals cases a <;> cases b <;> first | contradiction | rfl

theorem persists (h : CTS.halted (source a b i)) (l : i≤j) : CTS.halted (source a b j) := by
  induction l with
  | refl => exact h
  | @step t _ ih =>
    rw [step,CTS.next,show (source a b t).tape=[] from ih];exact ih

theorem productive (j : Nat) : ¬CTS.halted (source true true j) := by
  intro e
  have h := persists e (show j≤8*j by omega)
  rw [returned] at h
  exact (by unfold CTS.halted;decide : ¬CTS.halted (initial true true)) h

theorem halted (a b : Bool) (j : Nat) :
    CTS.halted (source a b j) ↔ (a && b)=false ∧ endStep a≤j := by
  by_cases e : (a && b)=false
  · exact ⟨fun g => ⟨e,by
      by_cases h : endStep a≤j
      · exact h
      exact False.elim ((exhausted e).2.2 j (by omega) g)⟩,fun g => persists (exhausted e).2.1 g.2⟩
  have g : a=true ∧ b=true := by simpa using e
  obtain ⟨rfl,rfl⟩ := g
  exact iff_of_false (productive j) (fun p => e p.1)

theorem increasing (l : i<j) : stamp i<stamp j := by
  have a : ∀ x y : Fin 8,x.val<y.val → offset x.val<offset y.val := by decide
  have g : ∀ x : Fin 8,offset x.val≤39 := by decide
  let x : Fin 8 := ⟨i%8,by omega⟩
  let y : Fin 8 := ⟨j%8,by omega⟩
  change 44*(i/8)+offset x.val<44*(j/8)+offset y.val
  by_cases e : i/8=j/8
  · have := a x y (by dsimp [x,y];omega);omega
  have := g x;omega

theorem later (r j : Nat) : stamp (8*r+j)=44*r+stamp j := by
  rw [stamp,stamp,show (8*r+j)/8=r+j/8 by omega,show (8*r+j)%8=j%8 by omega]
  omega

theorem sameReader (r j : Nat) : reader (8*r+j)=reader j := by
  rw [reader,reader,show (8*r+j)%8=j%8 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex

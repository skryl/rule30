import Rule30.PentaIndex

/-! Each frame calls the same directory exactly once at its middle
digit. The two adapters route its address and prepare the carry for
the next frame. No part of the frame depends on the directory. -/
namespace Rule30.Penta
variable {α : Type} [DecidableEq α]

def idle (S : List α) : Tape := List.replicate (4*depth S) 0
def ambient (S : List α) (q : Bool) := channel q (idle S)
def entered (S : List α) (q : Bool) (a : α) := 0::query S q a
def rotated (S : List α) (q : Bool) := signal q++idle S++[0]
def exit (S : List α) (c : Controller α) (q : Bool) (a : α) :=
  if c.last a then rotated S q else ambient S (c.move q a)

def front (S : List α) (a : α) := switch (idle S) (path (address S a))
def back (S : List α) (c : Controller α) (a : α) :=
  if c.ok false a && c.ok true a then switch (path (address S a)) (idle S)
  else let q := c.ok true a
       adapt (entered S q a) (exit S c q a)

def frame (S : List α) (c : Controller α) (a : α) :=
  front S a ++ [4] ++ back S c a

def encode (S : List α) (c : Controller α) (w : List α) :=
  w.flatMap (frame S c)

def emit (S : List α) (c : Controller α) (q : Bool) (a : α) :=
  let v := encode S c (c.output q a)
  if c.last a then v else if c.wrap a then key 0 0 v else v

def program (S : List α) (c : Controller α) := directory S (emit S c)

theorem span (S : List α) (a : α) :
    (path (address S a)).length=(idle S).length := by
  rw [sizePath,address,bits.size,idle,List.length_replicate]

theorem openFrame (P : Tape) (S : List α) (q : Bool) (a : α) :
    Maps P (ambient S q) (entered S q a) (front S a) [] :=
  switched P q _ _ (span S a).symm

theorem exitSize (S : List α) (c : Controller α) (q : Bool) (a : α) :
    (entered S q a).length=(exit S c q a).length := by
  have f (b : Bool) : (signal b).length=4 := by cases b <;> rfl
  unfold exit
  split <;> simp only [entered,query,rotated,ambient,channel,List.length_cons,
    List.length_append,f,span,List.length_nil,Nat.zero_add]

theorem closeFrame (P : Tape) (S : List α) (c : Controller α) (l : Legal c)
    (q : Bool) (a : α) (e : c.ok q a=true) :
    Maps P (entered S q a) (exit S c q a) (back S c a) [] := by
  rw [back]
  split
  · rename_i h
    obtain ⟨m,n⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨u,v,z⟩ := l a m n
    have f : c.move q a=q := by cases q <;> assumption
    rw [exit,z,f]
    exact switched P q _ _ (span S a)
  rename_i h
  have f : c.ok true a=q := by
    cases q
    · rw [e] at h
      cases x : c.ok true a
      · rfl
      rw [x] at h;contradiction
    exact e
  rw [f]
  exact routed P _ _ (exitSize S c q a)

theorem issue (S : List α) (c : Controller α) (q : Bool) (a : α) (h : a∈S) :
    let P := program S c
    Maps P (entered S q a) (entered S q a) [4] (emit S c q a) := by
  let P := program S c
  have f : send P 0 [4]=⟨0,P⟩ := by
    rw [send,zeroProgram]
    change (⟨0,P++[]⟩ : State)=_
    rw [List.append_nil]
  exact Maps.cons f (read P S (emit S c) q a h)

theorem frameRun (S : List α) (c : Controller α) (l : Legal c)
    (q : Bool) (a : α) (h : a∈S) (e : c.ok q a=true) :
    Maps (program S c) (ambient S q) (exit S c q a) (frame S c a) (emit S c q a) := by
  have k := ((openFrame _ S q a).join (issue S c q a h)).join (closeFrame _ S c l q a e)
  rw [List.nil_append,List.append_nil] at k
  exact k

theorem encode.append (S : List α) (c : Controller α) (a b : List α) :
    encode S c (a++b)=encode S c a++encode S c b := by
  rw [encode,List.flatMap_append]
  rfl

end Rule30.Penta

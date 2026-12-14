import Rule30.WatchCascade

/-!
A dedicated decoder reads both computed slots. Its expression stays
correct in separate diagnostic copies with either one of the two
physical cells complemented at the input, all other cells unchanged.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual.Drive

def reader : List Nat :=
  packet .clear++[10,10,7,6,9,8,8,9,12,11,7,8,9,11,3,2,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

abbrev Edit := Fin 3

def mask (e : Edit) := if e.val=1 then 1 else if e.val=2 then 256 else 0

def change (e : Edit) (s : Row) :=
  if e.val=1 then flip s 2 else if e.val=2 then flip s 10 else s

def operation (x y : Bool) := x && !y

theorem length : (plan reader).length=400 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem table : ∀ q r : Bool, ∀ e : Edit,
    let x := reference q r ^^^ (mask e <<< 1)
    legal reader x=true ∧
      fits (feed (plan reader) x) (operation (x.testBit 1) (x.testBit 9))=true := by decide +kernel

theorem edit (e : Edit) (cs : List Nat) (w : Nat) :
    change e (input cs w)=input cs (w ^^^ mask e) := by
  unfold change mask
  split
  · exact (Control.bit_flip cs w 0).symm
  split
  · exact (Control.bit_flip cs w 8).symm
  simp

variable {w : Nat} {q r : Bool}

theorem use (h : Pair w q r) (cs : List Nat) (e : Edit) :
    let s := change e (input (reader++cs) w)
    ∃ v, Held v (operation (s 2) (s 10)) ∧ Gap s 400 (input cs v) := by
  have m : Match ((w ^^^ mask e) <<< 1) (reference q r ^^^ (mask e <<< 1)) 616 := by
    intro i hi
    rw [Nat.shiftLeft_xor_distrib,Nat.testBit_xor,Nat.testBit_xor,h i hi]
  have n : Match ((w ^^^ mask e) <<< 1) (reference q r ^^^ (mask e <<< 1))
      (216+(plan reader).length) := by rw [length];exact m
  obtain ⟨a,b⟩ := table q r e
  obtain ⟨j,k,_⟩ := Replay.restore reader cs (by decide) n a b
  rw [length] at k
  dsimp only
  rw [edit]
  refine ⟨_,?_,k⟩
  have l : input (reader++cs) (w ^^^ mask e) 2=
      (reference q r ^^^ (mask e <<< 1)).testBit 1 :=
    (right (tape (plan (reader++cs))) _ 1).trans (m _ (by decide))
  have r' : input (reader++cs) (w ^^^ mask e) 10=
      (reference q r ^^^ (mask e <<< 1)).testBit 9 :=
    (right (tape (plan (reader++cs))) _ 9).trans (m _ (by decide))
  rw [l,r']
  exact j

theorem sensitive (a b : Bool) (w : Nat) (cs : List Nat) (e : Edit) :
    let s := input (setup a b++(reader++cs)) w
    let s' := change e (run s 5600)
    run s' 400 2=(s' 2 && !s' 10) := by
  obtain ⟨h,v⟩ := prepare a b (reader++cs) w
  obtain ⟨u,t,k⟩ := use h cs e
  dsimp only
  rw [v.eq,k.eq,stored _ t]
  rfl

theorem consequence (a b : Bool) (w : Nat) (e : Edit) :
    let s := input (setup a b++(reader++probe)) w
    let s' := change e (run s 5600)
    if s' 2 && !s' 10 then First s' 401 else ¬ alarm.eventually s' := by
  obtain ⟨h,v⟩ := prepare a b (reader++probe) w
  obtain ⟨u,t,k⟩ := use h probe e
  dsimp only
  rw [v.eq]
  unfold operation at t
  let s := change e (input (reader++probe) (origin a b w))
  change if s 2 && !s 10 then First s 401 else ¬ alarm.eventually s
  cases z : (s 2 && !s 10) <;> rw [z] at t
  · exact mt k.eventual.mp (skip t.value)
  have p := k.completes (take t.value)
  rw [show 400+1=401 by decide] at p
  exact p

theorem original (a b : Bool) (w : Nat) (cs : List Nat) :
    ∃ v, Held v ((a ^^ b) && !(!a)) ∧
      Gap (input (setup a b++(reader++cs)) w) 6000 (input cs v) := by
  obtain ⟨h,v⟩ := prepare a b (reader++cs) w
  obtain ⟨i,j⟩ := h.bits (reader++cs)
  obtain ⟨u,t,k⟩ := use h cs 0
  have d (s : Row) : change 0 s=s := rfl
  rw [d,i,j] at t
  rw [d] at k
  exact ⟨u,t,v.trans k⟩

end Rule30.Watched.Control.Store.Replay.Dual.Drive

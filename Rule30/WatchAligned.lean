import Rule30.WatchEncoding

/-!
A few extra high ticks in the false branch fix the spatial
phase of the infinite background even in absolute coordinates.
-/
namespace Rule30.Watched.Control

def pad (m : Nat) := (10-(4*m)%10)%10

def aligned (m : Nat) := hold m [0,pad m+54,3]

theorem aligned_length (m : Nat) :
    (plan (aligned m)).length=4*m+60+pad m := by
  rw [aligned,hold_length]
  simp only [plan,List.flatMap_cons,List.flatMap_nil,List.length_append,
    op,List.length_cons,List.length_replicate,List.length_nil]
  omega

theorem aligned_width (m : Nat) :
    width (aligned m)=155*((4*m+60+pad m)/10) := by
  rw [width,span,aligned_length]
  unfold pad
  omega

theorem aligned_even (m : Nat) : (plan (aligned m)).length%2=0 := by
  rw [aligned_length]
  unfold pad
  omega

theorem same_left (m w i : Nat) (h : width (aligned m)≤i) :
    input (aligned m) w (-↑i)=ground 0 i := by
  rw [input,launch,left]
  have p := fixed _ (aligned_even m) (i-width (aligned m))
  rw [show i-width (aligned m)+span (plan (aligned m))=i by
    change i-width (aligned m)+width (aligned m)=i
    omega] at p
  rw [p,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  rw [aligned_width] at h ⊢
  omega

theorem same_right (m w i : Nat) (h : w.log2<i) :
    input (aligned m) w (2+↑i)=false := (operand _ _ _).trans (short _ _ h)

theorem aligned_test {w m : Nat} (h : live w m) :
    let s := input (aligned m) w
    if (word w m).testBit 0 then First s (4*m+1) else ¬ alarm.eventually s := by
  have a := loop [0,pad m+54,3] h
  let x := word w m <<< 1
  have b := jump [0,pad m+54,3] x (by simp [x,Nat.testBit_shiftLeft])
  have k : (act 0 x).testBit 0=(word w m).testBit 0 := by
    change (tick false (word w m <<< 1)).testBit 0=_
    rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft];cases (word w m).testBit 0 <;> rfl
  cases t : (word w m).testBit 0
  · have c := jump [pad m+54,3] (act 0 x) (k.trans t)
    obtain ⟨p,q⟩ := safe_exit (high (pad m) (tick false (act 0 x)))
    change ¬ alarm.eventually (input (hold m [0,pad m+54,3]) w)
    rw [a.eventual]
    apply mt b.eventual.mp
    apply mt c.eventual.mp
    change ¬ alarm.eventually (launch [3] (high (pad m+54) (tick false (act 0 x))))
    rw [high_add,p.eventual]
    exact q.silent
  exact (a.trans b).report ((gate _ _).mpr (k.trans t))

theorem delayed {g : Gates.Op} {a b : Bool} {w : Nat}
    (h : Delayed.present w g a b) (n : Nat) :
    let s := input (aligned (13+2*n)) w
    if Gates.result g a b then First s (53+8*n) else ¬ alarm.eventually s := by
  have p := aligned_test (Delayed.retain h (2*n)).1
  rw [show 4*(13+2*n)+1=53+8*n by omega,Delayed.latched h] at p
  exact p

end Rule30.Watched.Control

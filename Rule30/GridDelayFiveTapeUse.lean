import Rule30.GridDelayFiveTapeRound

/-!
The written target feeds the next tape cell immediately. With q
initially low both possible unmasked actions recur on the same row.
The lower tape is unrestricted and its information survives.
-/
namespace Rule30.Grid.DelayWord.Five.Tape
open Ruler (frame)

def turn (a : Bits) : Nat → Bits
  | 0 => a
  | n+1 => cycle (turn a n)

theorem at_round {x : Row} (h : footer x) (m : Nat) :
    read (round x m)=turn (read x) m := by
  induction m with
  | zero => rw [round,Nat.mul_zero,Ruler.origin,turn]
  | succ m ih => rw [(running h m).2.2.2,ih,turn]

theorem four (a : Bits) : turn a 4=a := by
  exact (show ∀ p q z w,turn ⟨p,q,z,w⟩ 4=⟨p,q,z,w⟩ by decide) a.p a.q a.z a.w

theorem repeats (a : Bits) (r m : Nat) : turn a (r+4*m)=turn a r := by
  have f (v : Nat) : turn a (v+4)=turn a v := by
    induction v with
    | zero => exact four a
    | succ v ih =>
      rw [show v+1+4=v+4+1 by omega,turn,ih,turn]
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,f,ih]

def rank (p z : Bool) : Nat :=
  if p then (if z then 1 else 3) else (if z then 2 else 0)

def distance (a : Bits) (d e : Bool) : Fin 4 :=
  ⟨(rank d e+4-rank a.p a.z)%4,by omega⟩

theorem all_pairs (a : Bits) (d e : Bool) :
    ∃ i : Fin 4,(turn a i.val).p=d ∧ (turn a i.val).z=e ∧ (turn a i.val).q=a.q := by
  have p : ∀ p q z w d e,
      let t : Bits := ⟨p,q,z,w⟩
      let b := turn t (distance t d e).val
      b.p=d ∧ b.z=e ∧ b.q=q := by decide +kernel
  exact ⟨distance a d e,p a.p a.q a.z a.w d e⟩

theorem controls {x : Row} (h : footer x) (d e : Bool) :
    ∃ i<4,∀ m,
      let a := read (round x (i+4*m))
      a.p=d ∧ a.z=e ∧ a.q=(read x).q := by
  obtain ⟨i,f⟩ := all_pairs (read x) d e
  refine ⟨i.val,i.isLt,fun m => ?_⟩
  dsimp only
  rw [at_round h,repeats]
  exact f

theorem write {x : Row} (h : footer x) :
    let a := read x
    let y := frame x 1024
    y (-33)=(a.w ^^ (a.p || a.q)) ∧
      frame x 1025 (-34)=(y (-34) ^^ (y (-33) || a.z)) := by
  have g := (execute h).2.2
  have f := congrArg Bits.z g
  have d := congrArg Bits.w g
  dsimp only [read,answer] at f d
  refine ⟨d,?_⟩
  rw [show (1025:Nat)=1024+1 by rfl,HiddenTile.advance,
    show (-34:Int)+1= -33 by decide,show (-34:Int)+2= -32 by decide,localRule,f]
  rfl

theorem choose_output {x : Row} (h : footer x) (b : Bool) :
    let y := frame x 1024
    frame (replace y (-33) b) 1 (-34)=(y (-34) ^^ (b || (read x).z)) := by
  have f := congrArg Bits.z (execute h).2.2
  dsimp only [read,answer] at f
  let z := replace (frame x 1024) (-33) b
  change (z (-34) ^^ (z (-33) || z (-32)))=_
  unfold z
  rw [replace,if_neg (by decide),replace,if_pos rfl,replace,if_neg (by decide),f]
  rfl

def pulseAt (a : Bits) (b : Bool) : Fin 4 :=
  distance a (b ^^ (turn a (distance a false false).val).w) false

theorem pulse_cases (a : Bits) (h : a.q=false) (b : Bool) :
    ∃ i : Fin 4,(turn a i.val).z=false ∧ (answer (turn a i.val)).w=b := by
  have p : ∀ p q z w b,
      let t : Bits := ⟨p,q,z,w⟩
      let u := turn t (pulseAt t b).val
      q=false → u.z=false ∧ (answer u).w=b := by decide +kernel
  exact ⟨pulseAt a b,p a.p a.q a.z a.w b h⟩

/-- For either desired pulse, an unmodified live run sends it
directly into the next tape cell once in each four-round cycle. -/
theorem pulses {x : Row} (h : footer x) (z : x (-31)=false) (b : Bool) :
    ∃ i<4,∀ m,
      let y := round x (i+4*m)
      let v := frame y 1024
      (read y).z=false ∧ v (-33)=b ∧ frame y 1025 (-34)=(v (-34) ^^ b) := by
  obtain ⟨i,c,e⟩ := pulse_cases (read x) z b
  refine ⟨i.val,i.isLt,fun m => ?_⟩
  let r := i.val+4*m
  have d : read (round x r)=turn (read x) i.val := (at_round h _).trans (repeats ..)
  have a : (read (round x r)).z=false := by rw [d,c]
  have g := congrArg Bits.w (execute (returns h r)).2.2
  rw [d,e] at g
  dsimp only [read] at g
  refine ⟨a,g,?_⟩
  exact (write (returns h r)).2.trans (by rw [g,a,Bool.or_false])

theorem preserved {x y : Row} (h : footer x) (g : footer y) {j : Int} (v : x j≠y j) :
    ∃ r,j≤r ∧ r≤-30 ∧ ∀ t,Rightmost (frame x t) (frame y t) r := by
  have a : ∀ r> -30,x r=y r := fun r k => (h r (by omega)).trans (g _ (by omega)).symm
  obtain ⟨r,e⟩ := exists_rightmost (fun d => v (congrFun d j)) a
  have b : ¬r<j := fun l => v (e.2 _ l)
  have c : ¬-30<r := fun l => e.1 (a _ l)
  exact ⟨r,by omega,by omega,Ruler.front e⟩

end Rule30.Grid.DelayWord.Five.Tape

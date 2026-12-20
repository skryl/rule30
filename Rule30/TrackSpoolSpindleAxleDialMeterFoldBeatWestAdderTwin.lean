import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderFixed

/-!
Two independently initialized registers. The last carry from the
first block directly controls the next. One format propagates an
increment across both, the other tests the first for zero while
decrementing and conditionally increments the second.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
namespace Twin
abbrev Register := List Bool

def bits : Register → Nat
  | [] => 0
  | a::v => a.toNat+2*bits v
def load (v : Register) (d : Bool) : Word := v.map fun a=>(a,d)
def program (u v : Register) (d : Bool) := load u d ++ load v false
def low (x : Row) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (result x (t+4)).toNat+2*low x (t+6) n

variable {u v : Register} {x : Row} {w z : Word} {t n : Nat} {d b c : Bool}

theorem length (u : Register) (d : Bool) : (load u d).length=u.length := List.length_map _

theorem payload (u : Register) (d : Bool) :
    first (load u d)=bits u ∧ second (load u d)=(if d then 2^u.length-1 else 0) := by
  unfold first second load
  induction u with
  | nil => cases d <;> decide
  | cons a u ih =>
    simp only [List.map_cons,number,bits,List.length_cons,ih.1,ih.2,Nat.pow_succ]
    have h := Nat.two_pow_pos u.length
    cases d <;> simp <;> omega

theorem bounded (u : Register) : bits u<2^u.length := by
  have h := bound Prod.fst (load u false)
  rw [←show first (load u false)=number Prod.fst (load u false) from rfl,
    (payload _ _).1,length] at h
  exact h

theorem split (x : Row) (t n : Nat) :
    read x t n=low x t n+2^n*(result x (t+6*n)).toNat := by
  induction n generalizing t with
  | zero => simp [read,low]
  | succ n ih =>
    rw [read,low,ih,show t+6*(n+1)=t+6+6*n by omega,Nat.pow_succ]
    rw [Nat.mul_add,Nat.mul_comm (2^n) 2,Nat.mul_assoc 2 (2^n)]
    omega

theorem readLeft (h : Machine x t c (w++z)) :
    read x t w.length=first w+second w+c.toNat := by
  induction w generalizing t c with
  | nil => simp only [List.nil_append] at h; simp [read,h.here,first,second,number]
  | cons p w ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,read,h.sum,ih h.next]
    have a := (table p c).2.2.2
    simp only [first,second,number] at *
    omega

theorem links (h : Machine x t c (program u v d)) :
    let a := t+6*u.length
    let g := result x a
    let m := bits u+(if d then 2^u.length-1 else 0)+c.toNat
    (g=true ↔ 2^u.length≤m) ∧
    low x t u.length+2^u.length*g.toNat=m ∧
    Machine x a g (load v false) ∧
    read x a v.length=bits v+g.toNat := by
  have a := h.after (load v false)
  have f := readLeft (w:=load u d) (z:=load v false) h
  rw [length] at a
  rw [length,(payload _ _).1,(payload _ _).2,split] at f
  have g := arithmetic (load u d) c
  rw [length,(payload _ _).1,(payload _ _).2,←a.here] at g
  have z := a.add
  rw [length,(payload _ _).1,(payload _ _).2,←a.here] at z
  exact ⟨g,f,by rw [a.here];exact a,by simpa using z⟩

theorem increment (h : Machine x t (!b) (program u v false)) :
    let a := t+6*u.length
    let flag := (!b && decide (bits u+1=2^u.length))
    result x a=flag ∧
    low x t u.length=(bits u+(!b).toNat)%2^u.length ∧
    read x a v.length=bits v+flag.toNat := by
  obtain ⟨g,f,_,z⟩ := links h
  have l := bounded u
  have e : result x (t+6*u.length)=(!b && decide (bits u+1=2^u.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [g]
    cases b <;> simp <;> omega
  refine ⟨e,?_,by rw [←e];exact z⟩
  cases r : result x (t+6*u.length)
  · rw [r] at f g
    have k : bits u+(!b).toNat<2^u.length := by simp at g;omega
    rw [Nat.mod_eq_of_lt k]
    simpa using f
  · rw [r] at f g
    have k : bits u+(!b).toNat=2^u.length := by
      simp at g
      cases b <;> simp_all <;> omega
    rw [k,Nat.mod_self]
    simp at f
    omega

theorem transfer (h : Machine x t false (program u v true)) :
    let a := t+6*u.length
    result x a=decide (0<bits u) ∧
    low x t u.length=(if bits u=0 then 2^u.length-1 else bits u-1) ∧
    read x a v.length=bits v+(decide (0<bits u)).toNat := by
  obtain ⟨g,f,_,z⟩ := links h
  have p := Nat.two_pow_pos u.length
  have e : result x (t+6*u.length)=decide (0<bits u) := by
    apply Bool.eq_iff_iff.mpr
    rw [g]
    simp
    omega
  refine ⟨e,?_,by rw [←e];exact z⟩
  rw [e] at f
  by_cases k : bits u=0
  · simpa [k] using f
  have q := decide_eq_true (show 0<bits u by omega)
  rw [q] at f
  simp at f
  rw [if_neg k]
  omega

end Twin
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder

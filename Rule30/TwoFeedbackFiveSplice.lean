import Rule30.TwoFeedbackFiveDwell

/-!
Independence of two adjoining regions on the initial tape.
After a word and a sufficiently long run of rotations, varying the
word has no effect beyond its own width, whatever suffix follows.
-/
namespace Rule30.Two.Feedback.Five.Dwell
open Recurrent Control Routing.Op

theorem append (u v : List Bool) (y : Row) : load (u++v) y=load u (load v y) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,load,ih,load]

theorem preserve (u : List Bool) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load u x) (57*u.length+n) (load u y) := by
  induction u with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,load] using h
  | cons b u ih =>
    rw [List.length_cons,show 57*(u.length+1)+n=19*(commands b).length+(57*u.length+n) by
      rw [show (commands b).length=3 by rfl];omega]
    exact Dense.pins (safe b) ih

theorem fixed (u : List Bool) (x y : Row) : Pins (load u x) (57*u.length) (load u y) := by
  have e := preserve (x:=x) (y:=y) (n:=0) u (fun i lo hi => by omega)
  rwa [Nat.add_zero] at e

private theorem ret {x y : Row} {u : List Bool} (e : LeftEq x (load u y)) :
    LeftEq (frame x (3*u.length)) y := by
  induction u generalizing x with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact e
  | cons b u ih =>
    have p (q : Bool) : (Dense.cmd (code q)).Safe := Dense.shielded (by decide +revert +kernel)
    have single {q : Bool} {r z : Row} (h : LeftEq r ((Dense.cmd (code q)).load z)) :
        LeftEq (Recurrent.turn r) z := by
      intro i hi
      have a := (readied (p q) h).2 i hi
      change run r 13 (i+13-19)=_ at a
      rw [show i+13-19=i-6 by omega] at a
      exact a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add]
    apply ih
    rw [show (3:Nat)=0+1+1+1 by rfl,frame_step,frame_step,frame_step,frame_zero]
    have h : LeftEq x ((Dense.cmd (code b)).load
        ((Dense.cmd (code false)).load ((Dense.cmd (code false)).load (load u y)))) := e
    exact single (single (single h))

/-- A flip at the next input appears at the outermost new address
    with a polarity independent of the unread suffix. -/
theorem address (u : List Bool) (x y : Row) :
    let j : Int := -57*↑u.length-1
    (load u x j ^^ load u y j) = (x (-1) ^^ y (-1)) := by
  let z : Row := fun i => if i<0 then load u x i else load u y i
  have a : LeftEq z (load u x) := fun _ hi => if_pos hi
  have b : LeftEq (load u y) (load u y) := fun _ _ => rfl
  have p := ret a (-1) (by decide)
  have q := ret b (-1) (by decide)
  unfold frame at p q
  have e := edge z (load u y) (13*(3*u.length)) (-1-6*↑(3*u.length:Nat)) (by
    intro i hi
    unfold z
    split
    · exact fixed u x y i (by omega) (by omega)
    · rfl)
  rw [p,q,a _ (by omega),show -1-6*↑(3*u.length:Nat)-↑(13*(3*u.length):Nat)=
      -57*↑u.length-1 by omega] at e
  exact e.symm

private theorem back {x y : Row} {i : Int} {t : Nat}
    (p : run x t (i+t)=run y t (i+t))
    (h : ∀ j, i<j → j≤i+2*t → x j=y j) : x i=y i := by
  let z : Row := fun j => if j≤i+2*t then x j else y j
  have a : run z t (i+t)=run x t (i+t) := by
    apply light_cone
    intro j _ hj
    exact if_pos (by omega : j≤i+2*t)
  have e := edge z y t (i+t) (by
    intro j hj
    unfold z
    split
    · exact h j (by omega) (by omega)
    · rfl)
  rw [a,p,show i+↑t-↑t=i by omega,show z i=x i from if_pos (by omega : i≤i+2*t)] at e
  have cancel (a b c : Bool) : (a ^^ a)=(b ^^ c) → b=c := by decide +revert
  exact cancel _ _ _ e

private theorem band (u : List Bool) (y : Row) (g : Nat) :
    Pins (load u (load (List.replicate g false) y)) (57*(u.length+g)) (load u profile) := by
  have p : Pins (load (List.replicate g false) y) (57*g) profile := by
    intro i lo hi
    exact (fixed _ y profile i (by rw [List.length_replicate];omega) hi).trans (hold g i hi)
  rw [Nat.mul_add]
  exact preserve u p

theorem separate {u v : List Bool} (e : u.length=v.length) {g : Nat}
    (h : 939+711*u.length≤57*(u.length+g)) (y : Row)
    (i : Int) (hi : i < -57*↑(u.length+g:Nat)) :
    load u (load (List.replicate g false) y) i=load v (load (List.replicate g false) y) i := by
  let z := load (List.replicate g false) y
  let n := u.length
  let p : Int := -57*↑(u.length+g:Nat)
  have center (w : List Bool) (hw : w.length=n) (j : Int)
      (lo : p≤j) (high : j<p+78*n) : load w z j=profile j := by
    unfold p n at *
    exact (band w y g j (by omega) (by omega)).trans (tail w j (by omega))
  have far (k : Nat) : ∀ j : Int, p-k≤j → j<p → load u z j=load v z j := by
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro j lo high
      by_cases prev : p-k≤j
      · exact ih j prev high
      apply back (t:=13*(3*n))
      · have emit (w : List Bool) (hw : w.length=n) :
            run (load w z) (13*(3*n)) (j+↑(13*(3*n):Nat))=z (j+57*n) := by
          have a := ret (u:=w) (y:=z) (x:=load w z) (fun _ _ => rfl) (j+57*n)
            (by unfold p n at *;omega)
          unfold frame at a
          rw [hw,show j+57*n-6*↑(3*n:Nat)=j+↑(13*(3*n):Nat) by omega] at a
          exact a
        exact (emit u rfl).trans (emit v e.symm).symm
      intro l lower upper
      by_cases past : l<p
      · exact ih l (by omega) past
      exact (center u rfl l (by omega) (by omega)).trans
        (center v e.symm l (by omega) (by omega)).symm
  exact far (p-i).toNat i (by omega) hi

end Rule30.Two.Feedback.Five.Dwell

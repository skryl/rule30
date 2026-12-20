import Rule30.LampStopBorrowTriplePacket

/-!
All observations below are individual cells of the ordinary evolution.
Two of the output borrows pass the very same site, two ticks apart.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {x : Row} {j : Int} {t n : Nat} {g h r q : Bool} {w : List Bool}

theorem low_line (x : Row) (j : Int) (t i : Nat) (l : i<n) :
    low (line x j t n) i=run x (t+i) (j+↑i+1-↑t) := by
  induction i generalizing n j t with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [low,line,List.getD,readAt]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      change low (line x (j+2) (t+1) n) i=_
      rw [ih _ _ (by omega)]
      congr 1 <;> omega

theorem tap (u v : List Digit) (a : Reads x (j-1) t (u++v)) (s : List Digit)
    (e : trim (line x j t 9)=s) (k i : Nat) (l : 0<k) (z : k≤u.length) (p : i<9) :
    run x (t+(k+i)) (j+↑i+1-↑k-↑t)=sample s u k i := by
  rw [show t+(k+i)=t+k+i by omega,
    show j+↑i+1-↑k-↑t=j+↑i+1-↑(t+k:Nat) by omega,←low_line _ _ _ _ p,
    partial_line _ _ a k l z,e,sample]

theorem Ready.head (a : Ready x j t g h r (q::w)) :
    let b := q ^^ g
    let d := b ^^ h
    run x (t+2) (j+1-↑t)=b ∧ run x (t+6) (j+5-↑t)=d ∧
    run x (t+11) (j+6-↑t)=(!(d ^^ r)) := by
  have z := tap (packet q) (program w) a.1 _ a.2.2
  have e := z 1 1 (by decide) (by simp) (by decide)
  have f := z 1 5 (by decide) (by simp) (by decide)
  have l := z 3 8 (by decide) (by simp) (by decide)
  obtain ⟨m,n,p,_⟩ := circuit g h r q a.2.1
  rw [m,show j+↑(1:Nat)+1-↑(1:Nat)=j+1 by omega] at e
  rw [n,show j+↑(5:Nat)+1-↑(1:Nat)=j+5 by omega] at f
  rw [p,show j+↑(8:Nat)+1-↑(3:Nat)=j+6 by omega] at l
  exact ⟨e,f,l⟩

theorem Ready.read (a : Ready x j t g h r w) (i : Nat) (l : i<w.length) :
    let u := t+10*i
    run x (u+2) (j+1-↑u)=(result g w)[i]'(by simpa) ∧
    run x (u+6) (j+5-↑u)=(result h (result g w))[i]'(by simpa) ∧
    run x (u+11) (j+6-↑u)=(!(result r (result h (result g w)))[i]'(by simpa)) := by
  induction w generalizing g h r t i with
  | nil => simp at l
  | cons q w ih =>
    cases i with
    | zero => rw [Nat.mul_zero,Nat.add_zero];exact a.head
    | succ i =>
      rw [show t+10*(i+1)=t+10+10*i by omega]
      exact ih a.next i (by simpa using l)

theorem Ready.boundary (a : Ready x j t g h r w) :
    Ready x j (t+10*w.length) (last g w) (last h (result g w))
      (last r (result h (result g w))) [] := by
  induction w generalizing t g h r with
  | nil => exact a
  | cons q w ih =>
    rw [List.length_cons,show t+10*(w.length+1)=t+10+10*w.length by omega]
    exact ih a.next

theorem Ready.final (a : Ready x j t g h r []) :
    run x (t+2) (j+1-↑t)=g ∧ run x (t+11) (j+4-↑t)=h ∧
    run x (t+13) (j+4-↑t)=r := by
  have f : Reads x (j-1) t (stop++[]) := by rw [List.append_nil];exact a.1
  have z := tap stop [] f _ a.2.2
  have d := z 1 1 (by decide) (by decide) (by decide)
  have e := z 4 7 (by decide) (by decide) (by decide)
  have l := z 5 8 (by decide) (by decide) (by decide)
  obtain ⟨m,n,p⟩ := terminal g h r a.2.1
  rw [m,show j+↑(1:Nat)+1-↑(1:Nat)=j+1 by omega] at d
  rw [n,show j+↑(7:Nat)+1-↑(4:Nat)=j+4 by omega] at e
  rw [p,show j+↑(8:Nat)+1-↑(5:Nat)=j+4 by omega] at l
  exact ⟨d,e,l⟩

theorem Ready.flags (a : Ready x j t g h r w) :
    let u := t+10*w.length
    run x (u+2) (j+1-↑u)=last g w ∧ run x (u+11) (j+4-↑u)=last h (result g w) ∧
      run x (u+13) (j+4-↑u)=last r (result h (result g w)) :=
  a.boundary.final

end Rule30.LampStop.Borrow.Triple

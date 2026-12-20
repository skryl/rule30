import Rule30.LampStopQuintWakeRippleEditAlarm
import Rule30.LampStopQuintWakeRippleOutput

/-!
Arbitrarily many sum cells and the stationary detector can all
depend on one *generated* raw site, on one fixed installation.
The intervening adder may instead overwrite its carry in a later
ordinary operation, also without changing the receiver.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple.Total.Sensor
open Meet.Filter (translated close AtPort First hit rings)
open Meet.Filter.Shift (edited FirstEdit)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000

variable {m n : Nat} {w : List Digit}

def passing (w : List Digit) : Prop := ∀p∈w,p.1≠p.2

theorem preserves (h : passing w) (x : Bool) : carry x w=x := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    have q : nextBit x p=x := (by decide : ∀a b c,a≠b → nextBit c (a,b)=c)
      p.1 p.2 x (h p (by simp))
    rw [carry,q]
    exact ih (fun p v => h p (List.mem_cons_of_mem _ v)) x

theorem witnesses (k : Nat) : passing (List.replicate k (false,true)) := by
  intro p h
  have q := List.eq_of_mem_replicate h
  subst p
  decide

theorem reverses (a : 19≤m) (l : room m n w) (h : passing w) (b c d : Bool) :
    let x := device m n b c d w
    (∃s,hit (edited x (tick m) (site n w)) s) ↔ ¬rings x := by
  obtain ⟨u,v⟩ := outcomes a l b c d
  dsimp only
  rw [u,v,preserves h,preserves h]
  simp

theorem shared (a : 19≤m) (l : room m n w) (b c d e f g : Bool)
    (i : Int) (u : i≤0) : device m n b c d w i=device m n e f g w i := by
  rw [device,device,close,close,(normal a l b c d).west i u,(normal a l e f g).west i u]

def radius (m : Nat) (w : List Digit) := 15*(m+47)+208*w.length+1-cycles w

theorem spacing (m : Nat) (w : List Digit) :
    room m (radius m w) w ∧ stop m (radius m w) w=180*(16*(m+47)+208*w.length+1) := by
  have h := budget w
  unfold room stop radius Meet.finish Meet.duration Meet.date
  omega

theorem common (a : 19≤m) (b c d e f g : Bool) (u w : List Digit) (l : u.length=w.length)
    (i : Int) (q : i≤0) :
    device m (radius m u) b c d u i=device m (radius m w) e f g w i := by
  rw [device,device,close,close,(normal a (spacing m u).1 b c d).west i q,
    (normal a (spacing m w).1 e f g).west i q,(spacing m u).2,(spacing m w).2,l]

def tap (n : Nat) (u w : List Digit) : Int :=
  -860-↑(distance u)-origin w+60*↑n

private theorem shift (x : Row) (r : Nat) :
    run (translated x (origin w) n) r=translated (run x r) (origin w) n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext j
    rw [run,ih,step,translated,translated,translated,translated,run,step,
      show origin w-60*↑n+(j-1)=origin w-60*↑n+j-1 by omega,
      show origin w-60*↑n+(j+1)=origin w-60*↑n+j+1 by omega]

theorem digit (a : 19≤m) (b c d : Bool) (n : Nat) (u : List Digit) (p : Digit) (w : List Digit) :
    let v := u++p::w
    run (device m n b c d v) (Meet.finish m+(time u+1352)) (tap n u v)=
      sum (carry (b ^^ c ^^ d) u) p := by
  have f := latency u p w
  have q := Total.read a b c d u p w
  dsimp only at q ⊢
  rw [(input a b c d _).1] at q
  rw [device,Meet.Filter.front (by
      simp only [tap,origin,distance,List.length_append,List.length_cons,stop,Meet.Filter.cutoff]
      omega),source,shift,translated,
    show origin (u++p::w)-60*↑n+tap n u (u++p::w)= -860-↑(distance u) by unfold tap;omega]
  exact q

private theorem inspect (x : Row) (w : List Digit) (n T t u : Nat) (j : Int)
    (l : t+u≤T) (a : 0≤j) :
    run (flip (run (close T (translated x (origin w) n)) t) (site n w)) u j=
      run (flip (run x t) 40) u (origin w-60*↑n+j) := by
  have f : run (flip (run (close T (translated x (origin w) n)) t) (site n w)) u j=
      run (translated (flip (run x t) 40) (origin w) n) u j := by
    apply light_cone
    intro i e _
    rw [flip,Meet.Filter.front (by unfold Meet.Filter.cutoff;omega),
      shift,translated,translated,flip]
    have q : site n w=i ↔ 40=origin w-60*↑n+i := by unfold site;omega
    simp only [q]
  rw [f,shift,translated]

theorem altered (a : 19≤m) (b c d : Bool) (n : Nat) (u : List Digit) (p : Digit) (w : List Digit) :
    let v := u++p::w
    let y := device m n b c d v
    run (flip (run y (tick m)) (site n v)) (1330+(time u+1352)) (tap n u v)=
      sum (carry (!(b ^^ c ^^ d)) u) p := by
  dsimp only
  let v := u++p::w
  have g := Link.Edit.read (generated a b c d) u p w
  rw [Act.Total.low] at g
  have f := latency u p w
  have l := bound m n v
  have z : 0≤tap n u v := by
    simp only [v,tap,origin,distance,List.length_append,List.length_cons]
    omega
  have room : tick m + (1330+(time u+1352)) ≤ stop m n v := by unfold v at *;omega
  change run (flip (run (device m n b c d v) (tick m)) (site n v))
    (1330+(time u+1352)) (tap n u v)=_
  rw [device,source,inspect _ _ _ _ _ _ _ room z,
    show origin v-60*↑n+tap n u v= -860-↑(distance u) by unfold tap;omega,tick,run_add _ (Meet.date (m+38)) 110]
  unfold board
  exact g

theorem each (a : 19≤m) (b c d : Bool) (n : Nat) {u : List Digit} (h : passing u)
    (p : Digit) (w : List Digit) :
    let v := u++p::w
    let y := device m n b c d v
    run (flip (run y (tick m)) (site n v)) (1330+(time u+1352)) (tap n u v) ≠
      run y (Meet.finish m+(time u+1352)) (tap n u v) := by
  dsimp only
  rw [altered a,digit a,preserves h,preserves h]
  exact (by decide : ∀b x y,sum (!b) (x,y)≠sum b (x,y)) _ p.1 p.2

end Rule30.LampStop.Quint.Wake.Ripple.Total.Sensor

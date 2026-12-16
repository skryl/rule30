import Rule30.CanalBallotThreeClock

/-! Complete stationary suffix and alarm, with an arbitrary subset
of the three generated slots flipped in diagnostic runs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {a b u v w : Bool} {n k : Nat}

theorem terminal (l : 0<n) (e : answer (!a && b) u v w=true) :
    Cycle.Miss (movie n a b u v w) (Gate.Tag.offset n+21) := by
  obtain ⟨p,q⟩ := bright l e
  have r (i : Nat) : movie n a b u v w (start n+158+i)=run (movie n a b u v w (start n+158)) i := by
    rw [Nat.add_assoc,inside,inside,show 158=82+76 by decide,Nat.add_assoc,after,after,run_add]
  rw [show start n+158=Cycle.date (Gate.Tag.entry n)+5 by
    unfold start Train.lead Cycle.date Gate.Tag.entry;omega] at p q r
  have h := Cycle.fromZero (j:=Gate.Tag.entry n) (y:=movie n a b u v w)
    (fun i b => onClock (t:=i) (fun j a => q j (by omega)) 3) ⟨p.1,p.now.2⟩ r
  rw [show Cycle.date (Gate.Tag.entry n)+13=Gate.Tag.offset n+21
        by unfold Cycle.date Gate.Tag.entry Gate.Tag.offset;omega] at h
  exact h.2.2.2

theorem outcome (l : 0<n) (a b u v w : Bool) :
    ((∃t,Cycle.alarm (movie n a b u v w) t) ↔ answer (!a && b) u v w=true) ∧
    (answer (!a && b) u v w=true → Cycle.Miss (movie n a b u v w) (229+1677*n)) := by
  rw [show 229+1677*n=Gate.Tag.offset n+21 by unfold Gate.Tag.offset;omega]
  cases e : answer (!a && b) u v w with
  | false =>
    exact ⟨iff_of_false (fun ⟨t,g⟩ =>
      Cycle.dormant (fun i _ => onClock (t:=i) (fun j _ => dark l e j) 3) g)
      (by decide),fun h => False.elim (Bool.false_ne_true h)⟩
  | true =>
    have q := terminal l e
    exact ⟨iff_of_true ⟨_,q.2.2.2.1⟩ rfl,fun _ => q⟩

theorem sense (l : 0<n) (a b u v w : Bool) :
    let y := movie n a b u v w
    y (Train.lead n+63) 50=((!a && b) ^^ u) ∧
    y (Train.lead n+125) 26=(!(((!a && b) ^^ u) ^^ v)) ∧
    y (Train.lead n+145) 19=answer (!a && b) u v w := by
  dsimp only
  rw [show Train.lead n+63=start n+0 by rfl,show Train.lead n+125=start n+62 by
    unfold start;omega,show Train.lead n+145=start n+82 by unfold start;omega,
    inside,inside,inside]
  exact (supplied l a b).probes u v w

theorem grouping (a b u v w : Bool) :
    Gate.result a b (u ^^ v) w=answer (!a && b) u v w := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl

private theorem sameRead {x z : Nat → Row}
    (f : ∀i,Lower (x i) 0 (11+i) ∧ ¬hit (x i) 0)
    (g : ∀i,Lower (z i) 0 (11+i) ∧ ¬hit (z i) 0)
    (n : Nat) (q : 10≤k) : Gate.Tag.read n x k=Gate.Tag.read n z k := by
  let t := Gate.Tag.offset n+Cycle.time k
  obtain ⟨p,r⟩ := f t
  obtain ⟨u,v⟩ := g t
  have a : x t (-3)=z t (-3) := (p 3).trans (u 3).symm
  have b : x t (-7)=z t (-7) := (p 7).trans (u 7).symm
  have c : x t 0=z t 0 := p.current.trans u.current.symm
  have d : x t (-1)=z t (-1) := (p 1).trans (u 1).symm
  have j : x t (-2)=z t (-2) := (p 2).trans (u 2).symm
  rw [Gate.Tag.late _ _ q,Gate.Tag.late _ _ q]
  change Gate.Tag.later (x t) k=Gate.Tag.later (z t) k
  rw [Gate.Tag.later,Gate.Tag.later]
  split
  · rw [a,b]
  · rename_i m
    have h : clock (11+t)=false := by
      unfold t
      rw [Cycle.time,if_neg (by omega),m]
      unfold Gate.Tag.offset Cycle.date clock
      simp only
      rw [show (11+(208+1677*n+(13*((k-8)/3)+8+5)))%13=11 by omega]
      decide
    have l : x t 1=false := Bool.eq_false_iff.mpr (fun z => r ⟨p.current.trans h,z⟩)
    have o : z t 1=false := Bool.eq_false_iff.mpr (fun y => v ⟨u.current.trans h,y⟩)
    rw [l,o,c,d]
  rw [j]

theorem suffix (l : 0<n) (q : 11≤k) (h : Cycle.Covers (Gate.Tag.choice a b ((u ^^ v) ^^ w)) k) :
    Gate.Tag.read n (movie n a b u v w) k=
      (Cycle.current (Gate.Tag.choice a b ((u ^^ v) ^^ w)) k).tape := by
  cases e : answer (!a && b) u v w with
  | false =>
    have z := (grouping a b u v w).trans e
    have r (i : Nat) := Gate.Tag.silent n z i
    exact (sameRead (fun i => ⟨onClock (fun j _ => dark l e j),dark l e i⟩)
      (fun i => ⟨(r i).1,(r i).2.1⟩) n (k:=k) (by omega)).trans
      (Gate.Tag.continueRead n z (by omega))
  | true =>
    have p := (Gate.Tag.positive a b (u ^^ v) w).trans ((grouping a b u v w).trans e)
    have f : k=11 := by
      rcases h with g|g
      · omega
      rw [p] at g;contradiction
    have y : Gate.Tag.choice a b ((u ^^ v) ^^ w)=(true,true) := by
      revert p
      cases Gate.Tag.choice a b ((u ^^ v) ^^ w) with
      | mk i j => cases i <;> cases j <;> decide
    rw [f,y,Gate.Tag.late _ _ (by decide),Cycle.terminal.2.2.2]
    change Cycle.slot (!(movie n a b u v w (Gate.Tag.offset n+21) (-3))) _=[]
    simp [Cycle.slot,(terminal l e).2.1]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three

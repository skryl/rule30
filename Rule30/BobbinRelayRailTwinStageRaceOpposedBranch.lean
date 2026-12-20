import Rule30.BobbinRelayRailTwinStageRaceOpposedGate

/-!
Both alternatives work at the very same cut with the very same rear
and front. The one-cell substitution in the last theorem is a causal
control experiment. The ordinary orbit uses the actual generated value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x s : Tape} {n i j : Nat} {a v : Bool}

theorem low (hn : 2≤n) (p : 3≤i) (h : Joint x n i j a) (d : drop x n=arm false s) :
    Primed (steps x 510) (n+713) pulse 0 (Turn.lead true) ∧ drop (steps x 510) (n+713)=s := by
  have f : Future x n (train pulse [] 3).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain h.ahead p
  have w : Window x n (711+2) (word false).testBit :=
    fun r l => (congrFun d r).trans (if_pos l)
  have test : examine 711 (word false) (trace x n 4) (train pulse [] 3).reverse
      (trains.reverse ++ Turn.lead true)=true := by
    have z (u : Trace) :
        examine 711 (word false) u (train pulse [] 3).reverse (trains.reverse ++ Turn.lead true)=
        examine 711 (word false) [] (train pulse [] 3).reverse (trains.reverse ++ Turn.lead true) := by rfl
    rw [z]
    exact launchLow
  obtain ⟨u,t⟩ := Live.split (examine_ok hn w rfl f test)
  have r : trace (steps x 510) (n+713) 510=trains := u
  have fresh {y : Tape} {k : Nat} (z : At y k trains) (l : Future y k (Turn.lead true)) :
      Primed y k pulse 0 (Turn.lead true) :=
    ⟨rfl,(At.take (a:=pulse.take 4) (b:=trains.drop 4) z).1,rfl,l⟩
  refine ⟨fresh u t,?_⟩
  rw [Repeat.before,r,Rec.split,d,arm,Guard.pad,Rec.tail,trains,Repeat.packed]

theorem advance (p : 0<i) (h : Joint x n i j a) :
    Primed (steps x 15) n pulse (15*(i-1)) (Turn.lead a) := by
  have q := Renew.prefixTrain (r:=1) h.ahead p
  have u : At (steps x 15) n pulse := q
  have l : 15+15*(i-1)=15*i := by omega
  refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) u).1,?_,?_⟩
  · have t := h.ahead.1
    rw [←l,Nat.add_comm,Profile.join] at t
    have e : train pulse [] i=train pulse [] (i-1) ++ train pulse [] 1 := by
      rw [←append_train,show i-1+1=i by omega]
    rw [e, Nat.add_comm,steps_add] at t
    have z := (List.append_inj t (by rw [size,train_len];rfl)).1
    unfold past part
    rw [show 15*(i-1)%15=0 by omega,show 15*(i-1)/15=i-1 by omega];exact z
  rw [←steps_add,l]
  exact h.marker

theorem strong (s : Tape) :
    arm true s=Repeat.unscan pulse (Guard.tail false s) := by
  have e (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  have z : train pulse [] 34=train pulse [] 33 ++ pulse := by
    rw [append_train pulse 33 1];rfl
  change Guard.pad minusBits 713 34 s=Repeat.unscan pulse (Guard.pad minusBits 713 33 s)
  rw [Guard.pad,Guard.pad,Guard.Stable.preserve Guard.Stable.base,z,e]

theorem high (hn : 2≤n) (p : 3≤i) (h : Joint x n i j a) (d : drop x n=arm true s) :
    Primed (steps x 510) (n+713) pulse (15*(i-(!a).toNat)) (Turn.lead a) ∧
    drop (steps x 510) (n+713)=s := by
  have z := advance (by omega) h
  have u : trace (steps x 15) n 15=pulse := Renew.prefixTrain (r:=1) h.ahead (by omega)
  have e : drop (steps x 15) n=Guard.tail false s := by
    rw [Repeat.before,u,d,strong,Repeat.packed]
  have v := Guard.arithmetic hn z e (Nat.zero_le _)
  rw [←steps_add,show i-1+a.toNat-false.toNat=i-(!a).toNat by
    cases a <;> simp [Bool.toNat] <;> omega] at v
  exact v

def selected (i : Nat) (a v : Bool) := if v then i-(!a).toNat else 0

theorem route (hn : 2≤n) (p : 3≤i) (h : Joint x n i j a) (d : drop x n=arm v s) :
    Primed (steps x 510) (n+713) pulse (15*selected i a v) (Turn.lead (!v || a)) ∧
    drop (steps x 510) (n+713)=s := by
  cases v
  · exact low hn p h d
  · exact high hn p h d

theorem trial (hn : 2≤n) (p : 3≤i)
    (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) (v : Bool) :
    let y := replace (steps x 2) n v
    Primed (steps y 510) (n+713) pulse (15*selected i a v) (Turn.lead (!v || a)) ∧
    drop (steps y 510) (n+713)=s :=
  route hn p (transport hn (fun r l => (if_neg (show r≠n by omega)).symm) h) (setPort h d v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed

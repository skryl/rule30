import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceLoad

/-!
Both plates can be tested with arbitrary branch settings. A single
ordinary period before the normal action restores the canonical
incoming trits even when a diagnostic substitution was made.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


structure Edge (x : Tape) (n i : Nat) (a : Bool) : Prop where
  ahead : Ahead x n i
  marker : Future (steps x (15*i)) n (Turn.lead a)

namespace Edge

variable {x s : Tape} {n i j : Nat} {a b : Bool}

theorem advance (p : 0<i) (h : Edge x n i a) :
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


theorem advanceTail (p : 0<i) (h : Edge x n i a) (d : drop x n=s)
    (e : Repeat.unscan pulse s=s) : drop (steps x 15) n=s := by
  have u : trace (steps x 15) n 15=pulse := Renew.prefixTrain (r:=1) h.ahead p
  rw [Repeat.before,u,d]
  have v := Repeat.packed pulse s
  rw [e] at v
  exact v

theorem earlyClear (hn : 2≤n) (p : 0<i) (h : Edge x n i false)
    (d : drop x n=Drain.port false Drain.base) :
    Primed (steps x 180) (n+268) pulse 0 (Turn.lead false) ∧
    drop (steps x 180) (n+268)=Drain.base := by
  have f : Future x n (train pulse [] 1).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain h.ahead p
  have w : Window x n (266+2) (Drain.gate false).testBit :=
    fun r l => (congrFun d r).trans (if_pos l)
  have t : examine 266 (Drain.gate false) (trace x n 4) (train pulse [] 1).reverse
      (Drain.length12.reverse ++ Turn.lead false)=true := by
    have z (u : Trace) :
        examine 266 (Drain.gate false) u (train pulse [] 1).reverse
          (Drain.length12.reverse ++ Turn.lead false)=
        examine 266 (Drain.gate false) [] (train pulse [] 1).reverse
          (Drain.length12.reverse ++ Turn.lead false) := by rfl
    rw [z]
    exact Drain.clear
  obtain ⟨u,m⟩ := Live.split (examine_ok hn w rfl f t)
  have r : trace (steps x 180) (n+268) 180=Drain.length12 := u
  have fresh {y : Tape} {k : Nat} (z : At y k Drain.length12) (l : Future y k (Turn.lead false)) :
      Primed y k pulse 0 (Turn.lead false) :=
    ⟨rfl,(At.take (a:=pulse.take 4) (b:=Drain.length12.drop 4) z).1,rfl,l⟩
  refine ⟨fresh u m,?_⟩
  rw [Repeat.before,r,Rec.split,d,Drain.port,Guard.pad,Rec.tail,Drain.length12,Repeat.packed]

theorem early (hn : 2≤n) (p : 0<i) (h : Edge x n i false)
    (d : drop x n=Drain.port b Drain.base) :
    Primed (steps x 180) (n+268) pulse (15*(if b then i else 0)) (Turn.lead false) ∧
    drop (steps x 180) (n+268)=Drain.base := by
  cases b
  · exact earlyClear hn p h d
  rw [Drain.loadBase] at d
  have q := advanceTail p h d Drain.stable
  have u := Drain.throughFront hn (advance p h) (Stage.unpack (q.trans Drain.copies)).1
  rw [show i-1+12=i+11 by omega] at u
  rw [show (180:Nat)=15+15*11 by decide,steps_add]
  apply Guard.continueAt (w:=Drain.bits) (l:=268) (r:=11) (by decide) _ u
  rw [Guard.pad,Guard.Stable.repeatable Drain.stable]
  exact q.trans Drain.copies

theorem lateClear (hn : 2≤n) (p : 0<i) (h : Edge x n i a)
    (d : drop x n=Keep.port true tail) :
    Primed (steps x 120) (n+174) pulse 0 (Turn.lead false) ∧
    drop (steps x 120) (n+174)=tail := by
  have f : Future x n (train pulse [] 1).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact Renew.prefixTrain h.ahead p
  have w : Window x n (172+2) (Keep.gate true).testBit :=
    fun r l => (congrFun d r).trans (if_pos l)
  have t : examine 172 (Keep.gate true) (trace x n 4) (train pulse [] 1).reverse
      (Keep.length8.reverse ++ Turn.lead false)=true := by
    have z (u : Trace) :
        examine 172 (Keep.gate true) u (train pulse [] 1).reverse
          (Keep.length8.reverse ++ Turn.lead false)=
        examine 172 (Keep.gate true) [] (train pulse [] 1).reverse
          (Keep.length8.reverse ++ Turn.lead false) := by rfl
    rw [z]
    exact Keep.low
  obtain ⟨u,m⟩ := Live.split (examine_ok hn w rfl f t)
  have r : trace (steps x 120) (n+174) 120=Keep.length8 := u
  have fresh {y : Tape} {k : Nat} (z : At y k Keep.length8) (l : Future y k (Turn.lead false)) :
      Primed y k pulse 0 (Turn.lead false) :=
    ⟨rfl,(At.take (a:=pulse.take 4) (b:=Keep.length8.drop 4) z).1,rfl,l⟩
  refine ⟨fresh u m,?_⟩
  rw [Repeat.before,r,Rec.split,d,Keep.port,Guard.pad,Rec.tail,Keep.length8,Repeat.packed]

theorem late (hn : 2≤n) (p : 0<i) (h : Edge x n i a)
    (d : drop x n=Keep.port b tail) :
    Primed (steps x 120) (n+174) pulse (15*(if b then 0 else i)) (Turn.lead false) ∧
    drop (steps x 120) (n+174)=tail := by
  cases b with
  | true => exact lateClear hn p h d
  | false =>
    rw [Keep.port,Guard.pad,Guard.Stable.repeatable stable] at d
    change drop x n=Rec.concat Keep.bits.testBit 174 tail at d
    have q := advanceTail p h d (by rw [Guard.Stable.preserve Keep.locked,stable])
    have u := Keep.throughFront hn (advance p h) (Stage.unpack q).1
    rw [show i-1+8=i+7 by omega] at u
    rw [show (120:Nat)=15+15*7 by decide,steps_add]
    apply Guard.continueAt (w:=Keep.bits) (l:=174) (r:=7) (by decide) _ u
    rw [Guard.pad,Guard.Stable.repeatable stable]
    exact q

end Edge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice

import Rule30.BobbinRelayRailTwinStageTurnGatedRearPath

/-!
One and the same western supply in both branches. At tick one the
physical rear contact writes opposite bits. Twenty-three more ticks
finish the selected plate with an arbitrary common continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 46000000

def early : Bool → Nat
  | false => 0xbfa5961901eb7105805261d830a930e844824c409a9944cf97bb7dc3bf8545c7fca7696234db47bb3c80f5d4de0c2a
  | true => 0xbfa5961901eb7105805261d830a930e844824c409a9944cf97bb7dc3bf8545c7fca7696234db47bb3c80f5d4de0c29

def emitted := digits "02021212121021202021212"
def field (c : Bool) (s : Tape) :=
  Rec.concat (early c).testBit 376 (Repeat.unscan emitted s)

def wire (s : Tape) := send cold (field false s)

variable {x s : Tape} {n i j : Nat} {a c : Bool}

theorem load (c : Bool) (s : Tape) : fill (if c then hot else cold) (wire s)=field c s := by
  cases c
  · exact Repeat.fillSend _ _
  funext k
  match k with
  | 0 | 1 => rfl
  | k+2 =>
    have r : field true s (k+2)=field false s (k+2) := by
      rw [field,field,Rec.concat,Rec.concat]
      split
      · have u : early true=early false ^^^ 3 := by decide
        have v : Nat.testBit 3 (k+2)=false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show 3<2^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [u,Nat.testBit_xor,v,Bool.xor_false]
      rfl
    rw [r]
    exact congrFun (Repeat.fillSend cold (field false s)) (k+2)

theorem contact (h : Ends (steps x 24) n i j a)
    (w : Window (steps x 24) n 91 stem.testBit) :
    trace (steps x 24) (n+91) 23=edge ∧
    state (push x) (n+91)=(if j != 0 then hot else cold) := by
  have p := history h w
  rw [show (24:Nat)=23+1 by decide] at p
  rw [Profile.join] at p
  have q := List.append_inj p (size _ _ 23)
  refine ⟨q.1,?_⟩
  have r := q.2
  rw [show steps x (23+1)=steps (push x) 23 from steps_add _ 1 23,reverse_cancel] at r
  exact (List.cons.inj r).1

theorem write (h : Ends (steps x 24) n i j a)
    (w : Window (steps x 24) n 91 stem.testBit) (d : drop x (n+91)=wire s) :
    drop (push x) (n+91)=field (j != 0) s := by
  have p := Repeat.before x (n+91) 1
  change drop (push x) (n+91)=fill (state (push x) (n+91)) (drop x (n+91)) at p
  rw [p,(contact h w).2,d,load]

theorem pins (h : Ends (steps x 24) n i j a)
    (w : Window (steps x 24) n 91 stem.testBit) (d : drop x (n+91)=wire s) :
    x (n+90)=(j != 0) ∧ steps x 1 (n+91)=(j != 0) ∧ steps x 1 (n+92)=(j==0) := by
  have e := write h w d
  have y : (state (push x) (n+91)).bit=(j != 0) := by
    rw [(contact h w).2];cases (j != 0) <;> rfl
  refine ⟨(congrFun (RingScan.recover x) (n+90)).symm.trans y,?_,?_⟩
  · exact (congrFun e 0).trans (by cases (j != 0) <;> rfl)
  apply (congrFun e 1).trans
  rw [show (j==0)=(!(j != 0)) by change (j==0)=(!(!(j==0)));rw [Bool.not_not]]
  cases (j != 0) <;> rfl

theorem ready (h : Ends (steps x 24) n i j a)
    (w : Window (steps x 24) n 91 stem.testBit) (d : drop x (n+91)=wire s) :
    Window (steps x 24) (n+91) 376 (finalBlock (j != 0)).testBit ∧
    drop (steps x 24) (n+467)=s := by
  have e := write h w d
  have t := (contact h w).1
  have q : steps x 24=steps (push x) 23 := steps_add _ 1 23
  have u : Window (steps x 24) (n+91) 376 (finalBlock (j != 0)).testBit := by
    have l := (Stage.unpack e).1
    have y (c : Bool) :
        Repeat.manyBits edge (early c)%2^376=(finalBlock c)%2^376 := by
      cases c <;> decide +kernel
    intro k hk
    change drop (steps x 24) (n+91) k=_
    rw [q,Repeat.before,←q,t,fillLocalMany (x:=drop (push x) (n+91))
      (y:=(early (j != 0)).testBit) l _ k hk]
    have r := congrArg (fun v : Nat => v.testBit k) (y (j != 0))
    simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and] using r
  have o : trace (steps x 24) (n+467) 23=emitted :=
    (u.sweep t).trans (by cases (j != 0) <;> decide +kernel)
  refine ⟨u,?_⟩
  rw [q,Repeat.before,←q,o,show n+467=n+91+376 by omega,
    Rec.split,e,field,Rec.tail,Repeat.packed]

private theorem combine (w : Window x n 91 stem.testBit)
    (u : Window x (n+91) 376 (finalBlock c).testBit) :
    Window x (n+35) 432 (card c).testBit := by
  intro k hk
  by_cases t : k<56
  · have r : (card c)%2^56=stem >>> 35 := by cases c <;> decide +kernel
    have e := congrArg (fun v : Nat => v.testBit k) r.symm
    rw [Nat.add_assoc,w _ (by omega)]
    simpa only [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true t,
      Bool.true_and] using e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 56≤k by omega)
  have r : finalBlock c=card c >>> 56 := by cases c <;> decide +kernel
  rw [←Nat.add_assoc,u _ (by omega),r,Nat.testBit_shiftRight]

theorem transfer (hn : 2≤n) (h : Ends (steps x 24) n i j a)
    (w : Window (steps x 24) n 91 stem.testBit) (d : drop x (n+91)=wire s) :
    Primed (steps x 24) (n+467) pulse (15*(i+22)) (lead (j != 0)) ∧
    drop (steps x 24) (n+467)=s := by
  obtain ⟨u,t⟩ := ready h w d
  exact ⟨active (by omega) (enter hn h w) (combine w u), t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear

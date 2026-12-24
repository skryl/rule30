import Rule30.BobbinRelayRailTwinStageTurnGatedDouble

/-!
One shared wire is loaded by the two histories. The first contact
is visible on the original row. The attachment accepts any western
continuation in the same phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 48000000

def profile (c : Bool) :=
  if c then digits "2102120202121212102120202121" else digits "2102120202121212102120221020"
def phase := pulse++pulse.take 13
def raw : Nat := 0x1e5eedf70efe161aed09ada5807789eadb3cbddbee1d830a930e844824c677e3fd70f9
def wire (s : Tape) := Rec.concat raw.testBit 277 (Repeat.unscan phase s)

variable {x s : Tape} {n i j : Nat} {a : Bool}

theorem history (h : At x n (train clock stopMark (j+1))) :
    trace x n 28=profile (j != 0) := by
  cases j with
  | zero => exact (At.take (a:=(clock++stopMark).take 28)
      (b:=(clock++stopMark).drop 28) h).1
  | succ j =>
    rw [bne_iff_ne.mpr (show j+1≠0 by omega)]
    exact (At.take (a:=(clock++clock).take 28)
      (b:=clock.drop 13++train clock stopMark j) h).1

theorem contact (h : At (steps x 28) (n+130) (train clock stopMark (j+1)))
    (d : drop x (n+130)=wire s) :
    x (n+128)=(j != 0) ∧ x (n+129)=false ∧ steps x 1 (n+130)=(j==0) := by
  have p := history h
  rw [show (28:Nat)=27+1 by decide] at p
  rw [Profile.join] at p
  have t : profile (j != 0)=(profile (j != 0)).take 27++[if j != 0 then warm else cold] := by
    cases (j != 0) <;> rfl
  rw [t] at p
  have q := (List.append_inj p ((size _ _ 27).trans (by cases (j != 0) <;> rfl))).2
  rw [show steps x (27+1)=steps (push x) 27 from steps_add _ 1 27,reverse_cancel] at q
  have u : state (push x) (n+130)=(if j != 0 then warm else cold) := (List.cons.inj q).1
  have v := u
  rw [Growth.decode] at v
  change Growth.triple (x (n+128)) (x (n+129))=_ at v
  have aux (r t b : Bool) (e : Growth.triple r t=(if b then warm else cold)) :
      r=b ∧ t=false := by cases b <;> cases r <;> cases t <;> first | exact ⟨rfl,rfl⟩ | contradiction
  obtain ⟨r,m⟩ := aux _ _ _ v
  refine ⟨r,m,?_⟩
  have z := Repeat.before x (n+130) 1
  change drop (push x) (n+130)=fill (state (push x) (n+130)) (drop x (n+130)) at z
  rw [u,d] at z
  apply (congrFun z 0).trans
  rw [show (j==0)=(!(j != 0)) by change (j==0)=(!(!(j==0)));rw [Bool.not_not]]
  cases (j != 0) <;> rfl

theorem ready (h : At (steps x 28) (n+130) (train clock stopMark (j+1)))
    (d : drop x (n+130)=wire s) :
    Window (steps x 28) (n+130) 277 (suffix (j != 0)).testBit ∧
    drop (steps x 28) (n+407)=s := by
  have e := history h
  have l : Window x (n+130) 277 raw.testBit := (Stage.unpack d).1
  have u : Window (steps x 28) (n+130) 277 (suffix (j != 0)).testBit := by
    have y (c : Bool) : Repeat.manyBits (profile c) raw%2^277=suffix c%2^277 := by
      cases c <;> decide +kernel
    intro k hk
    change drop (steps x 28) (n+130) k=_
    rw [Repeat.before,e,fillLocalMany (x:=drop x (n+130)) (y:=raw.testBit) l _ k hk]
    have r := congrArg (fun v : Nat => v.testBit k) (y (j != 0))
    simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true hk,
      Bool.true_and] using r
  have o : trace (steps x 28) (n+407) 28=phase :=
    (u.sweep e).trans (by cases (j != 0) <;> decide +kernel)
  refine ⟨u,?_⟩
  rw [Repeat.before,o,show n+407=n+130+277 by omega,Rec.split,d,wire,
    Rec.tail,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double

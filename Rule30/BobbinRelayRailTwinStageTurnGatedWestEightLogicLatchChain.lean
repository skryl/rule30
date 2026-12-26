import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchWire

/-! Two consecutive updates on the four-literal physical launch. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Wire
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable (u v d e : Bool) (z : Nat)

def row := pre (input u v d e z)

theorem positive (i : Int) :
    row u v d e z i=
      if i=2 then u else if i=4 then v else if i=17 then d else if i=32 then e
      else row false false false false z i := by
  by_cases l : i<0
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [row,pre,Loop.boot,Loop.launch,if_pos l]
  have g (a b c f : Bool) : row a b c f z i=(input a b c f z).testBit i.toNat := by
    have h := Loop.lands (Loop.ring code) 14 (input a b c f z) i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega] at h
    exact h
  rw [g,g,projection]
  simp only [show (i.toNat=2)=(i=2) from propext (by omega),
    show (i.toNat=4)=(i=4) from propext (by omega),
    show (i.toNat=17)=(i=17) from propext (by omega),
    show (i.toNat=32)=(i=32) from propext (by omega)]

theorem pins :
    let r := row u v d e z
    let x := u && v
    (Rule30.run r 64 (-8),Rule30.run r 64 0,Rule30.run r 64 3)=(x,(!x && d),(x && d)) ∧
    (Rule30.run r 192 (-24),(Rule30.run r 192 (-16) || Rule30.run r 192 (-13)))=((!x && d),e) := by
  have a := signalsAt (input u v d e z) 0
  have b := signalsAt (input u v d e z) 1
  dsimp only [row] at a b ⊢
  rw [show 16+(128*0+48)=64 by omega,show (-8:Int)-16*↑(0:Nat)= -8 by omega,
    show (-8:Int)+8=0 by omega,show (-8:Int)+11=3 by omega,register] at a
  rw [show 16+(128*1+48)=192 by omega,show (-8:Int)-16*↑(1:Nat)= -24 by omega,
    show (-24:Int)+8= -16 by omega,show (-24:Int)+11= -13 by omega] at b
  have g := congrArg (fun r : Bool × Bool × Bool => (r.1,(r.2.1 || r.2.2))) b
  dsimp only [triple] at g
  exact ⟨a.trans (first u v d e z),g.trans (second u v d e z)⟩

theorem bitUpdate {x a b d y : Bool} (h : y=(!x && (a || b)))
    {z : Bool} (g : x=z) (l : (a || b)=d) : y=(!z && d) := by
  rw [h,g,l]

theorem combinePins {x y a b : Bool} (h : x=a) (g : y=b) : (x || y)=(a || b) := by rw [h,g]

theorem expand (x d : Bool) : ((!x && d) || (x && d))=d := by
  cases x <;> cases d <;> rfl

theorem chain :
    let r := row u v d e z
    let x := u && v
    let y := !x && d
    let f := !y && e
    Rule30.run r 16 1=x ∧
    Rule30.run r 80 (-5)=y ∧ Rule30.run r 144 (-15)=y ∧
    Rule30.run r 208 (-21)=f ∧ Rule30.run r 272 (-31)=f := by
  have h := loaded u v d e z
  have a := entryProduct h
  have b := forever h 0
  have c := forever h 1
  have f := pins u v d e z
  dsimp only [row] at f b c ⊢
  rw [show 16+128*0=16 by omega,show (1:Int)-16*↑(0:Nat)=1 by omega,
    show 16+48=64 by omega,show 16+64=80 by omega,show 16+128=144 by omega,
    show (1:Int)-9= -8 by omega,show (1:Int)-6= -5 by omega,show (1:Int)-1=0 by omega,
    show (1:Int)+2=3 by omega,show (1:Int)-16= -15 by omega] at b
  rw [show 16+128*1=144 by omega,show (1:Int)-16*↑(1:Nat)= -15 by omega,
    show 144+48=192 by omega,show 144+64=208 by omega,show 144+128=272 by omega,
    show (-15:Int)-9= -24 by omega,show (-15:Int)-6= -21 by omega,show (-15:Int)-1= -16 by omega,
    show (-15:Int)+2= -13 by omega,show (-15:Int)-16= -31 by omega] at c
  simp only [Prod.mk.injEq] at f
  have p : Rule30.run (pre (input u v d e z)) 80 (-5)=(!(u && v) && d) :=
    bitUpdate b.2.1 a ((combinePins f.1.2.1 f.1.2.2).trans (expand (u && v) d))
  have q : Rule30.run (pre (input u v d e z)) 144 (-15)=(!(u && v) && d) := b.2.2.trans p
  have g : Rule30.run (pre (input u v d e z)) 208 (-21)=(!(!(u && v) && d) && e) := bitUpdate c.2.1 q f.2.2
  exact ⟨a,p,q,g,c.2.2.trans g⟩

theorem continued (k : Nat) :
    let r := row u v d e z
    let t := 16+128*k
    let p : Int := 1-16*↑k
    Rule30.run r (t+48) (p-9)=Rule30.run r t p ∧
    Rule30.run r (t+64) (p-6)=
      (!Rule30.run r t p && (Rule30.run r (t+48) (p-1) || Rule30.run r (t+48) (p+2))) ∧
    Rule30.run r (t+128) (p-16)=Rule30.run r (t+64) (p-6) :=
  forever (loaded u v d e z) k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Wire

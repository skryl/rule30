import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicReset

/-!
An arbitrary finite list of NOR operands on the common period-65
background. Each operation can be followed by more such operations
and then any finite command suffix. The same row subsequently runs
the autonomous ordinary controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Script
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

def encode (ds : List Bool) := [three,six] ++ ds.flatMap block
def result (u v : Bool) (ds : List Bool) := ds.foldl nor (u && v)
def row (u v : Bool) (z : Nat) (ds : List Bool) (cs : List Op) :=
  launchWord (encode ds ++ cs) (input u v z)

theorem blockSize (d : Bool) : (block d).length=6 := by cases d <;> rfl

theorem size (ds : List Bool) : (encode ds).length=6*ds.length+2 := by
  have p : (ds.flatMap block).length=6*ds.length := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.flatMap_cons,List.length_append,blockSize,ih,List.length_cons]
      omega
  simp only [encode,List.length_append,p,List.length_cons,List.length_nil]
  omega

theorem combine (cs es : List Op) (w : Nat) :
    compute (cs++es) w=compute es (compute cs w) := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,compute,compute,ih]

theorem advance (ds : List Bool) {w : Nat} {x : Bool} (h : (state x).Holds w) :
    (state (ds.foldl nor x)).Holds (compute (ds.flatMap block) w) := by
  induction ds generalizing w x with
  | nil => exact h
  | cons d ds ih =>
    rw [List.flatMap_cons,List.foldl_cons,combine]
    exact ih (update h d)

theorem retained (u v : Bool) (z : Nat) (ds : List Bool) :
    (state (result u v ds)).Holds (compute (encode ds) (input u v z)) := by
  rw [encode,combine]
  exact advance ds (initial u v z).2

theorem pin (cs es : List Op) (w i : Nat) :
    Rule30.run (launchWord (cs++es) w) (8*cs.length) (0-↑cs.length+↑i)=
      (compute cs w).testBit i := (Command.before cs es w).2 i

theorem operand (cs es : List Op) (w : Nat) (d : Bool) :
    Rule30.run (launchWord (cs++(block d++es)) w) (8*cs.length) (0-↑cs.length-8)= !d := by
  rw [show (0:Int)-↑cs.length-8=0-↑cs.length-9+↑(1:Nat) by omega]
  cases d
  · exact (Command.read (i:=1) (Command.before cs (three::six::three::six::three::six::es) w).1
      (by decide)).trans (by decide +kernel)
  · exact (Command.read (i:=1) (Command.before cs (one::two::three::eight::three::six::es) w).1
      (by decide)).trans (by decide +kernel)

theorem visibleResult (u v : Bool) (z : Nat) (ds : List Bool) (cs : List Op) :
    Rule30.run (row u v z ds cs) (48*ds.length+16) (1-6*↑ds.length)=result u v ds := by
  have e := (pin (encode ds) cs (input u v z) 3).trans (visible (retained u v z ds))
  rw [size,show 8*(6*ds.length+2)=48*ds.length+16 by omega,
    show (0:Int)-↑(6*ds.length+2:Nat)+↑(3:Nat)=1-6*↑ds.length by omega] at e
  exact e

theorem every (u v : Bool) (z : Nat) (ds es : List Bool) (d : Bool) (cs : List Op) :
    let r := row u v z (ds++d::es) cs
    let t := 48*ds.length+16
    let p : Int := 1-6*↑ds.length
    Rule30.run r t p=result u v ds ∧
    Rule30.run r t (p-11)= !d ∧
    Rule30.run r (t+16) (p-2)=nor (Rule30.run r t p) d ∧
    Rule30.run r (t+48) (p-6)=Rule30.run r (t+16) (p-2) := by
  let later := es.flatMap block ++ cs
  let w := input u v z
  have shape : encode (ds++d::es) ++ cs=encode ds ++ (block d ++ later) := by
    simp only [encode,List.flatMap_append,List.flatMap_cons,List.append_assoc,later]
  have a := visibleResult u v z ds (block d ++ later)
  have b := operand (encode ds) later w d
  have c := pin (encode ds ++ head d) (tail d ++ later) w 3
  have f := pin (encode ds ++ block d) later w 3
  have len : (head d).length=2 := by cases d <;> rfl
  rw [List.length_append,len,combine,early (retained u v z ds),List.append_assoc,
    ←List.append_assoc (head d) (tail d),←show block d=head d++tail d from rfl] at c
  rw [List.length_append,blockSize,combine,visible (update (retained u v z ds) d),
    List.append_assoc] at f
  rw [size] at b c f
  rw [show 8*(6*ds.length+2)=48*ds.length+16 by omega,
    show (0:Int)-↑(6*ds.length+2:Nat)-8=1-6*↑ds.length-11 by omega] at b
  rw [show 8*(6*ds.length+2+2)=48*ds.length+16+16 by omega,
    show (0:Int)-↑(6*ds.length+2+2:Nat)+↑(3:Nat)=1-6*↑ds.length-2 by omega] at c
  rw [show 8*(6*ds.length+2+6)=48*ds.length+16+48 by omega,
    show (0:Int)-↑(6*ds.length+2+6:Nat)+↑(3:Nat)=1-6*↑ds.length-6 by omega] at f
  dsimp only [row]
  rw [shape]
  exact ⟨a,b,c.trans (congrArg (fun x => nor x d) a.symm),f.trans c.symm⟩

theorem fixed (u v : Bool) (z : Nat) (ds : List Bool) (cs : List Op) :
    let m := 6*ds.length+2+cs.length
    let r := row u v z ds cs
    (∀i : Nat,r i=(input u v z).testBit i) ∧
    (∀i≤(-6:Int)-545*↑m,r i=Command.band 0 i) ∧
    ∀k : Nat, WestEight.Holds (Rule30.run r (8*(m+k))) (0-↑(m+k:Nat))
       (history (compute (encode ds++cs) (input u v z)) k) := by
  have e := exactPatch (encode ds++cs) (input u v z)
  rw [List.length_append,size] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Script

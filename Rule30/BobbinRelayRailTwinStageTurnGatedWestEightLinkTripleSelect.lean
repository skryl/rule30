import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleContinue

/-! Regardless of the incoming word, modes 6 and 7 can negate
or preserve the three-input product at the next contact. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000

def together : Nat := 0xc000c0000000c0c0c00000c00000c0c0c000c000000000c0000000c00000c0c0
def after : Nat := 0x200040062000042024024002200204020000040420004000240240022002042
def nextOp (z : Bool) : Op := ⟨3,z⟩
def stage (e : Bool) (x : Nat) := update 1 (join 1 2 (pair e) x)%256

theorem gather : ∀(u v : Bool) (i : Fin 256),
    (Link.c u v).testBit i.val=true → together.testBit i.val=true := by decide +kernel
theorem nandMask : Logic.check (last true) together after=ones side := by decide +kernel
theorem following : ∀(e z : Bool) (i : Fin 256),after.testBit i.val=true →
    call (nextOp z) (stage e i.val)=((!(stage e i.val).testBit 0) ^^ z) := by decide +kernel

theorem filter (w : Nat) (u v : Bool) :
    Logic.accepts after (transfer (last true) (right w u v))=true := by
  apply Logic.transition nandMask
  exact gather u v ⟨right w u v%256,by omega⟩ (domain w u v)

theorem joinStep {x : Row} {o : Int} {e : Bool}
    (h : Strip x o 2 (pair e)) : word (Rule30.step x) (o-1) 8=stage e (word x o 8) := by
  let y := join 1 2 (pair e) (word x o 8)
  have a (i : Nat) (l : i<10) : y.testBit i=x (o-2+↑i) := by
    by_cases b : i<2
    · have p := join_left (L:=1) (j:=0) (x:=pair e) (y:=word x o 8) (by decide) b
      simp only [bit,Nat.one_mul,Nat.add_zero] at p
      exact p.trans (h i b).symm
    have p := join_right (L:=1) (j:=0) (x:=pair e) (y:=word x o 8) (show 2≤i by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at p
    unfold y
    rw [p,takeWord _ _ _ _ (by omega),show o+↑(i-2:Nat)=o-2+↑i by omega]
  change _=evolve y 1%256
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,pack_bit,show 256=2^8 by rfl,Nat.testBit_mod_two_pow]
  by_cases l : i<8
  · have d := clock _ _ _ _ a 1 i (by omega)
    rw [d,show o-2+↑i+↑(1:Nat)=o-1+↑i by omega]
    rfl
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

def Select (y : Row) (p : Int) := ∀z : Bool,
    call (nextOp z) (word y p 8)=((!y p) ^^ z)

theorem combine {x : Row} {o : Int} {u v e : Bool} {w : Nat}
    (h : Strip x o 2 (pair e)) (a : East x o (transfer (last true) (right w u v))) :
    Select (Rule30.step x) (o-1) := by
  have r := joinStep h
  rw [strip a] at r
  intro z
  have q := following e z ⟨transfer (last true) (right w u v)%256,by omega⟩ (filter w u v)
  dsimp only at q
  rw [←r,takeWord _ _ _ _ (by decide),show o-1+↑(0:Nat)=o-1 by omega] at q
  exact q

theorem localSelect {x : Row} {o : Int} {w : Nat} {u v e : Bool}
    (h : Strip x o 38 (raw u v e)) (a : East x o w) :
    Select (Rule30.run x 33) (o-5) := by
  obtain ⟨p,q,r,s⟩ := checks u v e
  obtain ⟨j,k,l,m⟩ := heads u v e
  have b := reduced (m:=29) h p
  have c := reduced (m:=20) b q
  have d := reduced (m:=11) c r
  have g := load d m (load c l (load b k (load h j a)))
  have t := combine (reduced (m:=2) d s) (u:=u) (v:=v) (w:=w) g
  simp only [←Rule30.run_add] at t
  rw [show o-1-1-1-1-1=o-5 by omega] at t
  exact t

theorem contact (d : Nat) (u v e : Bool) (w : Nat) (z : Bool) :
    call (nextOp z) (stored d u v e w%256)=((!(u && v && e)) ^^ z) := by
  have h := localSelect (data d u v e w)
    (control d u v e w (distance d-1) 1 (by unfold distance;omega)).2
  rw [←Rule30.run_add,show 8*(distance d-1)+33=date d by unfold date distance;omega,
    show -↑(distance d-1:Nat)-(5:Int)=site d by unfold site distance;omega] at h
  have a : East (Rule30.run (board d u v e w) (date d)) (site d) (stored d u v e w) := by
    intro i
    rw [←retained d u v e w [] _ _ (by rw [diagonal];omega)]
    exact register d u v e w [] i
  have b := a 0
  rw [show site d+↑(0:Nat)=site d by omega,product] at b
  have g := h z
  rwa [strip a,b] at g

theorem select (d : Nat) (u v e : Bool) (w : Nat) (z : Bool) (cs : List Op) :
    Rule30.run (initial d u v e w (nextOp z::cs)) (date d+8) (site d-1)=
      ((!(u && v && e)) ^^ z) := by
  rw [nextGate,contact]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple

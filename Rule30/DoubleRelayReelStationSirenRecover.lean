import Rule30.DoubleRelayReelStationSirenLoss

/-! The damaged marker lands as ordinary data. The feedback register
follows that data and regenerates a fresh flag on the all-high program. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
open HiddenTile HiddenTile.Holly.Home
open CyclicScan.Twin (after combine)
open Feed (Stream restore)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def reset (x : Row) := run (damage x) 12126
def busy : Stream := fun _ => true
def issue (r : Row) := seed busy high true r
def retry (x : Row) := run (reset x) period

variable {x y : Row} {h : Bool} {f : Stream} {i : Nat}

theorem landed (g : Prepared x y high true h) :
    Holly.Held (Fir.view (run (damage x) 12103) 14) (landing h y) (arrives (false,true)) := by
  let z := Fir.view (run (damage x) 808) (-766)
  have a := (launched g).receive
  have b := Nine.landed (x:=Nine.port z 1027) (y:=landing h y) (i:=6) ⟨a.1,a.2⟩
  have e : Recurrent.frame (Nine.port z 1027) 5=Fir.view (run (damage x) 12103) 14 := by
    funext j
    rw [Recurrent.frame,Nine.port.actual,Fir.view_run,←run_add]
    unfold z
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  rw [e] at b
  exact b

theorem lost (g : Prepared x y high true h) :
    get (run x 12205)=flag ∧ get (run (damage x) 12103)=ordinary true :=
  ⟨receiver g,payload (p:=(false,true)) (landed g)⟩

theorem written (g : Live x f i high true) : Live (reset x) f (i+1) idle (f i) := by
  have a : Holly.Held (after (damage x) 12103 14) (landing (f i) (tape f (i+1)))
      (arrives (false,true)) := landed g.ready
  obtain ⟨l,d⟩ := lowered (p:=(false,true)) (y:=(restore (f i)).load (tape f (i+1))) a
  have v := finished l d
  rw [combine,combine,show after (damage x) (12103+(8+15)) (14+(-3+ -11))=reset x by
    funext j;rw [CyclicScan.Twin.after,ForwardLoom.Braid.view,
      show (14:Int)+(-3+ -11)+j=j by omega];rfl] at v
  exact ⟨v.1,v.2⟩

theorem causal (g : Live x f i high true) :
    reset x 3=true ∧ run x period 3=false ∧ reset x 7=false ∧ run x period 7=true ∧
    reset x 4=run x period 4 ∧ Routing.Op.LeftEq (reset x) (run x period) := by
  have a := (written g).data.read
  have b := g.next.data.read
  have c := Prod.mk.inj a.1
  have d := Prod.mk.inj b.1
  exact ⟨c.1,d.1,c.2,d.2,a.2.trans b.2.symm,(written g).west.trans g.next.west.symm⟩

theorem again (g : Live x busy i high true) : Live (retry x) busy (i+2) high true :=
  (written g).next

theorem recover (g : Live x busy i high true) :
    send (run (reset x) 102)=ordinary true ∧
    get (run (reset x) 12205)=(false,true,false,false) ∧
    send (run (retry x) 102)=flag ∧ get (run (retry x) 12205)=flag :=
  ⟨sender (written g).ready,receiver (written g).ready,
    sender (again g).ready,receiver (again g).ready⟩

theorem quiet (g : Live x f i high true) (u : Nat) (l : u≤9752) :
    run (damage x) (808+u) sensor=Nine.beat 6 u := by
  have z := (launched g.ready).free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,←run_add,Fir.view] at z
  simpa only [Nine.beat,true_and] using z

theorem before (x : Row) (t : Nat) (l : t<808) :
    run (damage x) t sensor=run x (102+t) sensor := by
  rw [run_add]
  apply light_cone
  intro j _ u
  exact if_neg (by unfold sensor at u;omega)

theorem rejected (g : Live x f i high true) (t : Nat) (lt : t<12126) :
    ¬watch (damage x) t := by
  intro w
  have a : 808≤t+486 := by
    apply Decidable.byContradiction
    intro z
    let v := 556-t
    obtain ⟨u,b⟩ := Nine.high v
    rw [←w _ (by unfold v;omega),show t+(v+u.val)=556+u.val by unfold v;omega,
      before _ _ (by omega),show 102+(556+u.val)=658+u.val by omega,g.ready.blank] at b
    contradiction
  have l : t+587≤808+9752 := by
    apply Decidable.byContradiction
    intro z
    let v := 12126+658-t
    obtain ⟨u,b⟩ := Nine.high v
    rw [←w _ (by unfold v;omega),show t+(v+u.val)=12126+(658+u.val) by unfold v;omega,
      run_add,←reset,(written g).ready.blank] at b
    contradiction
  let u := t+486-808
  have r := w 486 (by decide)
  have q := w 587 (by decide)
  rw [show Nine.beat 0 486=false by decide,show t+486=808+u by unfold u;omega,
    quiet g _ (by unfold u;omega)] at r
  rw [show Nine.beat 0 587=true by decide,show t+587=808+(u+101) by unfold u;omega,
    quiet g _ (by unfold u;omega)] at q
  exact (by decide : (6:Holly.Phase)≠0) (MovingReel.watch.drop r q).1

end Rule30.DoubleRelay.Reel.Station.Siren

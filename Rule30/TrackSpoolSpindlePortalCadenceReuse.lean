import Rule30.TrackSpoolSpindlePortalCadencePass

/-!
An unbounded sequence of live, causally reused gate writes.
The original run never performs the diagnostic edit.
At a paired visit at least two spacings later the head tests
the very same ray, then either stops or proceeds one site farther.
The diagnostic copy makes the other decision.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence.Scan
open HeadContact (Train Clear Reaches probe Stops)
variable {m k : Nat}

def act (a b : Bool) (i m : Nat) :=
  let d := (drive a b).distance i
  (decide (d%2=0) && decide (m%2=1)) || sign a b (d/2)

theorem output (a b : Bool) (i m : Nat) :
    let e := drive a b
    let y := start e i m
    let z := whereAt e i
    done e i m z=(Ruler.frame y (e.distance i/2+1) z ^^ act a b i m) := by
  let e := drive a b
  let d := e.distance i/2
  obtain ⟨p,h⟩ := emission a b (2^i*m)
  obtain ⟨c,v⟩ := clear a b i m
  have f := Signal.step (record a b (2^i*m)) d
  rw [Signal.pass (d:=d) p (c.short (by unfold d e;omega)),Signal.through,h] at f
  have e₀ : e.site=(-6:Int) := rfl
  have g : Signal.head (d+1)-4=whereAt e i := by
    rw [whereAt,target,e₀];unfold Signal.head d;split <;> omega
  have u : Ruler.frame (record a b (2^i*m)) (d+1) (Signal.side d)=
      (decide (e.distance i%2=0) && decide (m%2=1)) := by
    by_cases l : e.distance i%2=0
    · have z := (e.bounds i).1
      have j : (drive a b).distance i=2*d := by change e.distance i=_;unfold d;omega
      rw [j] at c v
      rw [Signal.stored p c (by unfold d;omega),decide_eq_true l,Bool.true_and,
        ←v,show Signal.side d=(-2:Int)-↑(2*d:Nat) by unfold Signal.side Signal.head;omega]
    rw [decide_eq_false l,Bool.false_and]
    exact Signal.empty p (c.short (by change 2*d+1≤e.distance i;unfold d;omega))
  rw [u,record,translated,translated,translate,translate,g] at f
  exact f

theorem reads (e : Train) (i : Nat) (l : m+2≤2*k) :
    let x := start e i (2*k)
    let y := review e i m (2*k)
    let t := target e i
    Reaches x e.site t ∧ Reaches y e.site t ∧
    probe y e.site t=(!probe x e.site t) ∧
    (Stops y e.site t ↔ Reaches x e.site (t+1)) ∧
    (Reaches y e.site (t+1) ↔ Stops x e.site t) := by
  have a := launched e i (2*k)
  obtain ⟨b,c⟩ := again e i l
  have h := paired e i k
  have v : 0<target e i := by have := (valid e i).1;omega
  have r := decision a h v
  have s := decision b c v
  have u : review e i m (2*k) (e.site-↑(target e i))≠
      start e i (2*k) (e.site-↑(target e i)) := (persists e i l).1
  dsimp only
  refine ⟨(HeadContact.reaches_iff a).2 h,(HeadContact.reaches_iff b).2 c,?_⟩
  rw [s.1,r.1,s.2.1,r.2.2,s.2.2,r.2.1]
  exact (show ∀x y : Bool,x≠y →
    x=(!y) ∧ (x=true ↔ y=false) ∧ (x=false ↔ y=true) by decide) _ _ u

theorem repeated (a b : Bool) (i : Nat) (l : m+2≤2*k) :
    let e := drive a b
    let z := whereAt e i
    let t := target e i
    let x := start e i (2*k)
    let y := review e i m (2*k)
    i<t ∧
    done e i m z=(Ruler.frame (start e i m) (e.distance i/2+1) z ^^ act a b i m) ∧
    (∀w,swap e i m w≠done e i m w ↔ w=z) ∧
    Reaches x e.site t ∧ Reaches y e.site t ∧
    probe y e.site t=(!probe x e.site t) ∧
    (Stops y e.site t ↔ Reaches x e.site (t+1)) ∧
    (Reaches y e.site (t+1) ↔ Stops x e.site t) := by
  refine ⟨(valid _ _).1,output a b i m,?_,reads (drive a b) i l⟩
  intro w
  by_cases z : w=whereAt (drive a b) i <;> simp [swap,z]

end Cadence.Scan

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

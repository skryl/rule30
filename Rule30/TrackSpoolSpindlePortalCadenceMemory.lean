import Rule30.TrackSpoolSpindlePortalCadenceBoard

/-!
The working panel and one growing storage region on the same line.
Every eighth instruction the entire upper region returns. The two
data outputs at that return form the head of the next carry scan
into an unbounded western register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence
open HeadContact (Train Reaches probe write)
variable {x y : Row} {j : Int} {s : State}

theorem controlled (h : Holds x j s) (g : Wall x j)
    (a : Holds y j s) (b : Wall y j) :
    ∀i,j-44≤i → x i=y i := by
  intro i p
  by_cases e : j<i
  · have t := (g (i-j-1).toNat).trans (b (i-j-1).toNat).symm
    rwa [show j+1+↑(i-j-1).toNat=i by omega] at t
  have t := (h (j-i).toNat (by omega)).trans (a (j-i).toNat (by omega)).symm
  rwa [show j-↑(j-i).toNat=i by omega] at t

theorem reset (h : Holds x j s) (g : Wall x j) :
    ∀i,j-44≤i → Ruler.frame x 120 i=x i := by
  have e := h.later (g.clock 8) (Nat.le_refl 8)
  rw [period] at e
  exact controlled e (g.repeated 8) h g

def unit (a b : Bool) : State := ⟨false,a,b,true,true⟩

def drive (a b : Bool) : Train where
  seed := board (unit a b) (fun _=>false)
  site := -6
  period := 120
  active := by decide
  start := by
    obtain ⟨w,h⟩ := installed (unit a b) (fun _=>false)
    refine ⟨h.read.2.2.2.2,?_⟩
    intro i l
    rw [board,if_neg (by omega),if_neg (by omega)]
  ready := by
    obtain ⟨w,h⟩ := installed (unit a b) (fun _=>false)
    exact reset h w

theorem header (a b : Bool) (k : Nat) :
    let y := (drive a b).phase k
    y (-6)=true ∧ y (-5)=true ∧ y (-4)=b ∧ y (-3)=a := by
  obtain ⟨_,h⟩ := installed (unit a b) (fun _=>false)
  have u := (drive a b).reset k
  rw [show (drive a b).site=(-6:Int) by rfl] at u
  exact ⟨(u _ (by decide)).trans h.read.2.2.2.2,(u _ (by decide)).trans h.read.2.2.2.1,
    (u _ (by decide)).trans h.read.2.2.1,(u _ (by decide)).trans h.read.2.1⟩

theorem generated (a b : Bool) (k : Nat) :
    let x := (drive a b).seed
    let s := states (unit a b) (8*k+7)
    Ruler.frame x (120*k+108) (-5)=result s ∧
    Ruler.frame x (120*(k+1)) (-5)=result s ∧
    Ruler.frame x (120*(k+1)) (-6)=side s := by
  obtain ⟨_,u,v⟩ := forever (unit a b) (fun _=>false) (8*k+7)
  have f := (forever (unit a b) (fun _=>false) (8*k+7+1)).1.read.2.2.2.2
  rw [show 120*k+108=15*(8*k+7)+3 by omega,show 120*(k+1)=15*(8*k+7+1) by omega]
  exact ⟨u,v,f⟩

theorem unbounded (a b : Bool) (i m : Nat) :
    let e := drive a b
    let n := 2^i*m
    let p := e.phase n
    let z := e.phase (n+2^i)
    i<e.distance i ∧ e.distance i<240*2^i ∧
    p (e.ray i)=decide (m%2=1) ∧
    Reaches p (-6) (e.distance i) ∧ Reaches z (-6) (e.distance i) ∧
    probe z (-6) (e.distance i)=write p (-6) (e.distance i) ∧
    ∀k,0<k → k<2^i → ¬Reaches (e.phase (n+k)) (-6) (e.distance i) := by
  let e := drive a b
  have f : 2*e.spacing i=240*2^i := by
    change 2*(120*2^i)=_;omega
  have u := e.bounds i
  rw [f] at u
  have c := e.reaches i m
  exact ⟨u.1,u.2,e.value i m,c,e.reuse c⟩

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

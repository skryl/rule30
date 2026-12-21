import Rule30.TrackSpoolSpindlePortalCadenceReuse

/-!
The next ray to the west toggles or holds under control of the
stored result. Both operations occur infinitely often on the ordinary
orbit. A diagnostic one-bit edit at an earlier gate exchanges the later
physical operations at every paired launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence.Scan
open HeadContact (Train Clear)
variable {m k i : Nat} {x : Row} {z : Int}

/-- True for toggle, false for hold. Read from successive ordinary rows. -/
def toggles (x : Row) (z : Int) := x (z-1) ^^ Ruler.frame x 1 (z-1)

theorem update (x : Row) (z : Int) :
    toggles x z=(x z || x (z+1)) := by
  rw [toggles,HeadPilot.tick,Ruler.origin,localRule,
    show z-1+1=z by omega,show z-1+2=z+1 by omega]
  simp

theorem uses (e : Train) (p : 0<i) (c : Clear x e.site (target e i)) :
    toggles x (whereAt e i)=x (whereAt e i) := by
  have t := (valid e i).1
  rw [update,whereAt,c (e.site-↑(target e i)+1) (by omega) (by omega),Bool.or_false]

theorem changes (e : Train) (p : 0<i) (l : m+2≤2*k) :
    let z := whereAt e i
    toggles (review e i m (2*k)) z=(!toggles (start e i (2*k)) z) := by
  dsimp only
  rw [uses e p (again e i l).2,uses e p (paired e i k)]
  exact (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _ (persists e i l).1

theorem odd (e : Train) (i k : Nat) :
    toggles (start e i (2*k+1)) (whereAt e i)=true := by
  have v : start e i (2*k+1) (e.ray i)=true :=
    (e.value i (2*k+1)).trans (decide_eq_true (by omega))
  rw [update,whereAt,target]
  split
  · rw [show e.site-↑(e.distance i+1:Nat)+1=e.ray i by unfold Train.ray;omega,v,Bool.or_true]
  rw [show e.site-↑(e.distance i+0:Nat)=e.ray i by rfl,v,Bool.true_or]

theorem fourth (e : Train) (p : 0<i) (k : Nat) :
    toggles (start e i (4*k)) (whereAt e i)=false := by
  have c : Clear (start e i (4*k)) e.site (e.distance (i+2)) := by
    rw [start,←Nat.mul_assoc,show 2^i*4=2^(i+2) from (Nat.pow_add 2 i 2).symm]
    exact e.clear (i+2) k
  have a := valid e i
  have b := e.increasing (show i+1<i+2 by omega)
  rw [uses e p (c.short (by omega)),whereAt,c _ (by omega) (by omega)]

theorem exchange (a b : Bool) (p : 0<i) (l : m+2≤4*k) :
    let e := drive a b
    let z := whereAt e i
    done e i m z=(Ruler.frame (start e i m) (e.distance i/2+1) z ^^ act a b i m) ∧
    toggles (start e i (4*k+1)) z=true ∧
    toggles (start e i (4*k)) z=false ∧
    toggles (review e i m (4*k)) z=true := by
  let e := drive a b
  have f := fourth e p k
  have d := changes e p (m:=m) (k:=2*k) (by omega)
  dsimp only at d
  rw [show 2*(2*k)=4*k by omega,f] at d
  exact ⟨output a b i m,by rw [show 4*k+1=2*(2*k)+1 by omega];exact odd e i (2*k), f,d⟩

end Cadence.Scan

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal

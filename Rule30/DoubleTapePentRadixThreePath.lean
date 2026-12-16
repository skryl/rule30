import Rule30.DoubleTapePentRadixThreeTurn
import Rule30.HiddenTileHollyToggleAlarm

/-! Composable certificates for a Holly command sequence with live
pin exposures. They track support, the actual packet transition, and
the full protected sensor trace. -/
namespace Rule30.HiddenTile.Holly.Home.Radix
open Recurrent (frame)
open Fir (view)
open Hub (shift)
open Toggle (Op gate routeIn)
open Three (output)

abbrev Labels := Value → Phase
abbrev Tape := Row → Row
def entering (i : Value) := entry (arrive (label i))
def leaving (f : Map) (i : Value) := entry (f i)
def exposed (f : Map) (o : Op) (i : Value) := entry (routeIn o (f i))
def admitted (f : Map) (o : Op) (i : Value) := shift (f i) (o (f i))
def accepted (f : Map) (i : Value) := output (f i)

structure Path (n : Nat) (a b : Labels) (f : Tape) : Prop where
  west : ∀{x y : Row} {j : Int}, j<0 →
    (∀k,j+19*↑n≤k → k<0 → x k=y k) → f x j=f y j
  step : ∀{x y : Row} {i : Value}, Held x (f y) (a i) → Held (frame x n) y (b i)
  quiet : ∀{x y z : Row} {i r : Value} {j : Int} {t : Nat},
    Held x (f y) (a i) → Held z (f y) (a r) →
    t≤13*n → j+6*↑n< -234 → run x t j=run z t j

namespace Path
variable {m n : Nat} {a b c : Labels} {f g : Tape}

theorem join (p : Path m a b f) (q : Path n b c g) :
    Path (m+n) a c (fun y => f (g y)) := by
  constructor
  · intro x y j l h
    apply p.west l
    intro k u v
    apply q.west v
    exact fun _ _ r => h _ (by omega) r
  · intro x y i h
    rw [Recurrent.frame_add]
    exact q.step (p.step h)
  intro x y z i r j t u v l e
  by_cases h : t≤13*m
  · exact p.quiet u v h (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 13*m≤t by omega)
  rw [Home.resume,Home.resume z]
  exact q.quiet (p.step u) (p.step v) (by omega) (by omega)

theorem code (ks : Code) (len : cost ks=n) (ok : ∀i,apply ks (a i)=b i) :
    Path n a b (load ks) := by
  subst n
  constructor
  · exact fun l h => loadSame ks l h
  · intro x y i h
    have u := Held.step (a:=ks) (y:=y) h
    rwa [ok] at u
  intro x y z i r j t u v l e
  exact behind ks u v l (by omega)

theorem pin (s : Map) (o : Op) :
    Path 18 (exposed s o) (accepted (admitted s o)) gate := by
  constructor
  · intro x y j l h
    apply batchSame _ Toggle.guards.1 l
    intro z u v
    change j+19*↑(10:Nat)≤z at u
    apply batchSame [338699] (by simp [Toggle.guards.2.1]) v
    intro i e q
    change z+19*↑(1:Nat)≤i at e
    apply batchSame _ Toggle.guards.2.2 q
    intro k a b
    change i+19*↑(7:Nat)≤k at a
    exact h k (by omega) b
  · intro x y i h
    have p := Toggle.emit (y:=y) (i:=routeIn o (s i)) h
    have z := p.read (o (s i))
    have e : Hub.replace (view (run x 141) (-60)) 2 (o (s i))=view (run x 141) (-60) := by
      funext j
      rw [Hub.replace]
      split
      · rename_i l
        rw [l,p.pin,Toggle.atPin]
      rfl
    have l : view (run (view (run x 141) (-60)) 93) (-48)=frame x 18 := by
      funext j
      rw [Fir.view_run,←run_add,view,view,frame]
      congr 1 <;> omega
    rwa [e,l,Packet,Three.target_eq] at z
  intro x y z i r j t u v l e
  exact sameWest u.base v.base (by omega)

theorem advance (ks : Code) (len : cost ks=n) (s : Map) (o : Op)
    (ok : ∀i,apply ks (a i)=exposed s o i) :
    Path (n+18) a (accepted (admitted s o)) (fun y => load ks (gate y)) :=
  (code ks len ok).join (pin s o)

end Path

structure Control where
  stage : Tape
  next : Map
  checked : Path 792 entering (leaving next) stage

namespace Three

theorem exit_act (i : Value) : apply Toggle.afterGate (output i)=entry i := by
  decide +revert +kernel

theorem firstPath (o : Op) : Path 207 entering (accepted (admitted id o))
    (fun y => load (startCode o) (gate y)) :=
  Path.advance _ (start_cost o) id o (start_act o)

theorem nextPath (s : Map) (o : Op) : Path 198 (accepted s) (accepted (admitted s o))
    (feed o) :=
  Path.advance _ (next_cost o) s o (fun i => next_act o (s i))

theorem exitPath (s : Map) : Path 189 (accepted s) (leaving s) endTape :=
  Path.code _ Toggle.afterCost (fun i => exit_act (s i))

theorem planPath (p : Plan) : Path 792 entering (leaving p.next) (stage p) :=
  (((firstPath p.a).join (nextPath _ p.b)).join (nextPath _ p.c)).join (exitPath _)

def Plan.control (p : Plan) : Control := ⟨stage p,p.next,planPath p⟩

end Three
end Rule30.HiddenTile.Holly.Home.Radix

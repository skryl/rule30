import Rule30.TagRelayHead

/-! An active turn uses Toggle's invertible crossing. A certified
post-map acts on the two retained digits and the newly written bit.
The same proof applies to any alternative assignment at contact. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)
open Recurrent (frame)
open Hub (replace)

def front (i : Value) := Toggle.routeIn Hub.first i
def outlet (i : Value) := entry (Toggle.target (front i) (Hub.first i))
def replaceFirst (i : Value) (v : Bool) := Toggle.index (Toggle.group i) v

structure Return where
  next : Map
  back : Code
  timing : cost back=189
  action : ∀i,Holly.apply back (outlet i)=entry (next i)

variable {x y : Row} {i : Value} {f : Return} {s : Stock.Script} {k n : Nat}

theorem fixed (i : Value) : replaceFirst i (Hub.first i)=i := by decide +revert +kernel

theorem replaceBits (i : Value) (v : Bool) :
    Hub.first (replaceFirst i v)=v ∧
    Hub.second (replaceFirst i v)=Hub.second i ∧ Hub.third (replaceFirst i v)=Hub.third i :=
  by decide +revert +kernel

theorem out (i : Value) (v : Bool) :
    entry (Toggle.target (front i) v)=outlet (replaceFirst i v) := by decide +revert +kernel

theorem pin (h : Packet x (Toggle.gate y) (front i)) :
    run x 141 (-58)=Hub.first i :=
  (Toggle.emit h).pin.trans (Toggle.atPin Hub.first i)

theorem returnTo (h : Packet x (Toggle.gate y) (front i)) (v : Bool) :
    Held (view (run (replace (view (run x 141) (-60)) 2 v) 93) (-48))
      y (outlet (replaceFirst i v)) := by
  rw [←out]
  exact (Toggle.emit h).read v

theorem cross (h : Packet x (Toggle.gate y) (front i)) :
    Held (frame x 18) y (outlet i) := by
  have e : replace (view (run x 141) (-60)) 2 (Hub.first i)=view (run x 141) (-60) := by
    funext j
    rw [replace]
    split
    · rename_i a;rw [a,←pin h];rfl
    rfl
  have q := returnTo h (Hub.first i)
  rw [fixed,e] at q
  have a : view (run (view (run x 141) (-60)) 93) (-48)=frame x 18 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [a] at q

def Return.path (f : Return) : Path :=
  ⟨Toggle.beforeGate Hub.first,Toggle.gate,f.back,fun i => entry (front i),outlet,
    Hub.first,f.next,Toggle.beforeCost _,f.timing,Toggle.beforeAction _,
    fun h => pin h,fun h => cross h,f.action⟩
def Return.card (f : Return) := f.path.card

theorem landing (h : Round x i f.path y) (v : Bool) :
    Held (view (run (replace (run x 66987) 1184 v) 93) 1134)
      (load f.back y) (outlet (replaceFirst i v)) := by
  have q := returnTo (y:=load f.back y) (i:=i) h.sent v
  have e : view (run (view (run x 66846) 1242) 141) (-60)=view (run x 66987) 1182 := by
    funext j;rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  have a : replace (view (run x 66987) 1182) 2 v=view (replace (run x 66987) 1184 v) 1182 := by
    funext j;simp only [replace,view,show (1182:Int)+j=1184 ↔ j=2 by omega]
  have b (w : Row) : view (run (view w 1182) 93) (-48)=view (run w 93) 1134 := by
    funext j;rw [Fir.view_run,view,view,view]
    congr 1 <;> omega
  rwa [e,a,b] at q

theorem force (h : Round x i f.path y) (v : Bool) :
    Packet (run (replace (run x 66987) 1184 v) 2550) y (f.next (replaceFirst i v)) :=
  recovery (p:=f.path) (landing h v) (f.action _)

theorem changed (g : Stock.Ready x s n 0 i) (l : k<n) (e : s k=f.card) (v : Bool) :
    Stock.Change x s n i k 66987 (Stock.latch x k v)
      (Stock.splice s i k (f.next (replaceFirst (Stock.value s i k) v))) := by
  have h := launch (p:=f.path) g l e
  refine ⟨g,l,by decide,Stock.splice.old _ _ _ _,
    fun m z _ => Stock.splice.future _ _ _ _ m z,?_,?_⟩
  · rw [Stock.splice.now,Stock.latch,run_add]
    exact force h v
  intro t b
  by_cases a : t≤93
  · apply light_cone
    intro m _ w
    rw [Stock.latch,replace,if_neg (by unfold sensor at w;omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 93≤t by omega)
  change 93+u≤2550 at b
  have w := behind f.back (y:=Stock.tape s n (k+1)) (landing h v) h.landed
    (t:=u) (j:= -1984) (by rw [f.timing];omega) (by rw [f.timing];decide)
  rw [Fir.view_run,Fir.view_run,view,view] at w
  rw [Stock.latch,run_add x,run_add,run_add (run _ _),←run_add (run x (period*k)) 66987]
  exact w

end Rule30.TagRelay.Head

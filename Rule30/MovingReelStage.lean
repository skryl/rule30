import Rule30.MovingReelLayers

/-! Physical coordinates for a two-layer sweep. The lower tape
depends on the triples starting at index one. Its first argument
is read from Rule 30 itself. -/
namespace Rule30.MovingReel
open HiddenTile

def sourceAt (s : Source) (e : Bool) : Source := fun k =>
  if k=0 then (false,false,value s 0 ^^ e) else s k

theorem sourceAt.first (s : Source) (e : Bool) : value (sourceAt s e) 0=(value s 0 ^^ e) := by
  change rule false false (value s 0 ^^ e)=(value s 0 ^^ e)
  exact (by decide : ∀ b, rule false false b=b) _

theorem sourceAt.other (s : Source) (e : Bool) (k : Nat) :
    value (sourceAt s e) (k+1)=value s (k+1) := by simp [value,sourceAt]

theorem feed.ext {s u : Source} (n k : Nat) (h : ∀ j, k≤j → s j=u j) :
    feed s k n=feed u k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [feed,feed,block,block,h k (by omega),ih (k+1) (by intros;apply h;omega)]

theorem sourceAt.tape (s : Source) (e : Bool) (n : Nat) (y : Row) :
    prepare (sourceAt s e) n y=prepare s n y := by
  unfold prepare
  rw [feed.ext (s:=sourceAt s e) (u:=s) (n+1) 1 (by
    intro j hj
    rw [sourceAt,if_neg (by omega)])]

def launch (x : Row) (e : Bool) := edit (run x 11) e
def tick (i : Nat) := 80+10296*i
def site (i : Nat) (j : Int) : Int := j-34-4752*↑i
def atMap (x : Row) (e : Bool) (i : Nat) : Row :=
  fun j => run (launch x e) (69+10296*i) (site i j)

theorem atMap.raw (x : Row) (i : Nat) :
    atMap x false i=fun j => run x (tick i) (site i j) := by
  have z : launch x false=run x 11 := by funext j;simp [launch,edit]
  funext j
  rw [atMap,z,←run_add,show 11+(69+10296*i)=tick i by unfold tick;omega]

theorem atMap.frame (x : Row) (e : Bool) (i : Nat) :
    atMap x e i=sample (enter (run (launch x e) 69)) i := by
  funext j
  rw [atMap,sample,Recurrent.frame]
  unfold enter
  rw [Recurrent.translate,←run_add,site]
  congr 1 <;> omega

def Window (u v : Row) (s : Source) (k : Nat) :=
  Read u (value s k) (value s (k+1)) (value s (k+2)) ∧
  Read v (value s (k+1)) (value s (k+2)) (result s k)

def Built (x : Row) (s : Source) (n : Nat) (y : Row) :=
  Linked x (prepare s n y) (s 0).1 (s 0).2.1 (s 0).2.2

variable {x y : Row} {s : Source} {n k : Nat}

theorem Built.first (g : Built x s n y) : run x 11 (-1)=value s 0 := Linked.first g

theorem Built.measure (g : Built x s n y) (e : Bool) (l : k<n) :
    Window (atMap x e (slot k)) (atMap x e (slot k+1)) (sourceAt s e) k := by
  rw [atMap.frame,atMap.frame]
  apply visit (n:=n) (y:=y) _ l
  rw [sourceAt.tape,sourceAt.first]
  exact Linked.receive g e

theorem Built.sweep (g : Built x s n y) (l : k<n) :
    Window (atMap x false (slot k)) (atMap x false (slot k+1)) s k := by
  rw [atMap.frame,atMap.frame]
  apply visit (n:=n) (y:=y) _ l
  have r := Linked.receive g false
  rw [Bool.xor_false] at r
  exact r

def schedule (s : Source) (n : Nat) : Row :=
  layout (s 0).1 (s 0).2.1 (s 0).2.2 (prepare s n (fun _ => false))

theorem scheduled (s : Source) (n : Nat) :
    Built (schedule s n) s n (fun _ => false) := linked _ _ _ _

end Rule30.MovingReel

import Rule30.HiddenTileElmSite

/-! The same raw Queue renewals as Oak. Only the final continuation
changes. The high bits of the result now choose the direction of
an indefinitely travelling front. -/
namespace Rule30.HiddenTile.Elm
open Routing.Op (LeftEq)
open Fir (view)
open Ash (period)
open Oak (Menu drive turn front gate tape)
open Difference.Pivot.Port (Card Prepared paint)

def finish (n : Nat) := period*n+12965
def root := view wall 8688
def last (c : Card) := paint 0 c (view (Cedar.prepare 0 false root) 7)
def build (m : Menu) (k : Nat) : Nat → Row
  | 0 => last (m k)
  | d+1 => (turn (m k)).make (build m (k+1) d)
def base (m : Menu) (n k : Nat) := build m k (n-k)
def start (m : Menu) (n : Nat) (s : Bool) : Row := fun i =>
  if i<0 then base m n 0 i else if i=0 then s else decide (i=1)
def Loaded (m : Menu) (n k : Nat) (x : Row) := LeftEq x (base m n k)

variable {x : Row} {m : Menu} {n k i : Nat} {s : Bool}

theorem initial (m : Menu) (n : Nat) (s : Bool) :
    Loaded m n 0 (start m n s) ∧ start m n s 0=s :=
  ⟨fun _ hi => if_pos hi,by simp [start]⟩

theorem Loaded.earlier (g : Loaded m n k x) (l : k<n) :
    LeftEq x (Oak.cover (m k) (drive.make (base m n (k+1)))) := by
  rw [Loaded,base,show n-k=n-(k+1)+1 by omega,build] at g
  exact g

theorem Loaded.last (g : Loaded m n n x) :
    Prepared x 0 (x 0) (m n) (view (Cedar.prepare 0 false root) 7) := by
  rw [Loaded,base,Nat.sub_self,build] at g
  exact ⟨rfl,g⟩

theorem Loaded.ready (g : Loaded m n n x) :
    Cedar.Ready (Ash.arrive (front x)) ((m n).use (x 0)) source := by
  have a := g.last.next
  have v : Cedar.Entry (front x) 0 ((m n).use (x 0)) false root := by
    refine ⟨a.1,?_⟩
    intro i hi
    rw [front,view,a.2 _ (by omega),view,show (7:Int)+(-7+i)=i by omega]
  have q := v.ready
  have p : view root (0-8689)=source := by
    funext i
    rw [source,root,view,view,view]
    congr 1;omega
  rwa [Bool.xor_false,p] at q

theorem Loaded.inputs (g : Loaded m n k x) (l : k≤n) :
    Spruce.Window (Oak.window x) ((m k).use (x 0)) := by
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact Oak.raw (g.earlier h)
  exact g.ready.window

theorem Loaded.action (g : Loaded m n k x) (l : k<n) :
    Loaded m n (k+1) (run x period) ∧ run x period 0=(m k).use (x 0) := by
  have a := Oak.emitted (g.earlier l)
  obtain ⟨_,v,b,_⟩ := drive.send a.1 a.2.2
  change LeftEq (drive.exit (Oak.out x)) _ at v
  change drive.exit (Oak.out x) 0=_ at b
  rw [Oak.home] at v b
  rw [Oak.action,a.2.1,Bool.not_not] at b
  exact ⟨v,b⟩

theorem Loaded.live (g : Loaded m n 0 x) (l : i≤n) :
    Loaded m n i (gate x i) ∧ gate x i 0=Oak.state m (x 0) i := by
  induction i with
  | zero => exact ⟨g,rfl⟩
  | succ i ih =>
    obtain ⟨a,e⟩ := ih (by omega)
    rw [Oak.advance,Oak.state,←e]
    exact a.action l

theorem Loaded.window (g : Loaded m n 0 x) (l : i≤n) :
    Spruce.Window (tape x i) (Oak.state m (x 0) (i+1)) := by
  obtain ⟨a,e⟩ := g.live l
  rw [Oak.state,←e]
  exact a.inputs l

theorem Loaded.event (g : Loaded m n 0 x) (l : i≤n) :
    Oak.marked x i ↔ Oak.state m (x 0) (i+1)=true :=
  (Cedar.transcript (g.window l) 0).2.2.2.2.2

theorem arrive (x : Row) : Ash.arrive (front x)=view (run x 8642) (-8696) := by
  funext i
  rw [Ash.arrive,front,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem Loaded.deliver (g : Loaded m n n x) :
    Sent (view (run x 12965) (-8695)) ((m n).use (x 0)) := by
  have h := release g.ready
  rw [arrive,Fir.view_run,←run_add] at h
  have e : view (view (run x (8642+4323)) (-8696)) 1=view (run x 12965) (-8695) := by
    funext i;rw [view,view,view];congr 1;omega
  rwa [e] at h

theorem Loaded.output (g : Loaded m n 0 x) :
    Output (run x) (finish n) (Oak.state m (x 0) (n+1)) := by
  obtain ⟨a,e⟩ := g.live (i:=n) (by omega)
  rw [Output,finish,run_add,Oak.state,←e]
  exact a.deliver

end Rule30.HiddenTile.Elm

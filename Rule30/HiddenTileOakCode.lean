import Rule30.HiddenTileOakChoice

/-! Ultimately repeated cards provide a complete finite installation.
One bit changes the initial selector, with all cards fixed. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Birch (Exterior)
open Ash (period)

def Repeats (m : Menu) (n p : Nat) := 0<p ∧ ∀i,n≤i → m (i+p)=m i
def bound (k : Nat) := period*k+2^(2*(period*k))

variable {x : Row} {m : Menu} {n p a d : Nat}

theorem Repeats.same (r : Repeats m n p) : ground m (n+p)=ground m n :=
  Guarded.repeated (p:=stream m) (fun i l => congrArg turn (r.2 i l))

theorem Repeats.returned (r : Repeats m n p) (g : Ready m 0 x) (i : Int)
    (l : i≤ -1-↑(period*(n+p))) :
    right x (period*(n+p)) i=right x (period*n) (i+↑(period*p:Nat)) := by
  let j := i+↑(period*(n+p))
  have u := g.live (n+p) j (by unfold j;omega)
  rw [r.same] at u
  have h := u.trans ((g.live n) j (by unfold j;omega)).symm
  rw [right,right,show i+↑(period*p)+↑(period*n)=j by unfold j;rw [Nat.mul_add];omega]
  exact h

theorem Repeats.exterior (r : Repeats m n p) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ Exterior (ground m 0) a d := by
  have h := r.1
  have g := (loaded m false).1
  have e := determines (d:=period*p) (by unfold period;omega)
    (t:=period*(n+p)) (s:=period*n) (by unfold period;omega) (r.returned g)
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨period*(n+p)+a,d,l,by unfold bound;omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(period*(n+p)+a+k+d)= -1-↑(period*(n+p)+a+k)-↑d by omega,
    ←g _ (by omega),←g _ (by omega)]
  exact w _ (by omega)

def install (m : Menu) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => ground m 0 (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+2) => start m (w.head?.getD false) (-↑a+↑i.val)

theorem installed (l : 0<d) (e : Exterior (ground m 0) a d) (w : List Bool) :
    (install m a d l).row w=start m (w.head?.getD false) := by
  funext i
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    exact ((loaded ..).1 _ (by omega)).symm
  split
  · rw [show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  have h : 1<i := by omega
  simp [start,Guarded.seed,Period.read,show ¬i<0 by omega,show i≠0 by omega,show i≠1 by omega]

theorem literal (m : Menu) : Mast.flip (start m false) 0=start m true := by
  funext i
  rw [Mast.flip]
  by_cases h : i=0
  · rw [if_pos h,h,(loaded m false).2,(loaded m true).2];rfl
  simp [start,Guarded.seed,h]

theorem Repeats.installed (r : Repeats m n p) :
    ∃e : Encoding,∀s,e.row [s]=start m s := by
  obtain ⟨a,d,l,_,h⟩ := r.exterior
  exact ⟨install m a d l,fun s => Oak.installed l h [s]⟩

theorem onceRepeats (n : Nat) : Repeats (once n) (n+1) 1 := by
  refine ⟨by decide,?_⟩
  intro i hi
  simp [once,show i+1≠n by omega,show i≠n by omega]

end Rule30.HiddenTile.Oak
